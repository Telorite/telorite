import Lean

/- Reference transition system, authored from the independently declared
   lifecycle / acknowledgement contracts, not the application implementation.
   The clock is logical monotonic time.  These are safety theorems under
   the modeled transitions, not proofs of Tokio, networking, or storage. -/
set_option autoImplicit false

universe u
inductive Reach {S : Type u} (step : S → S → Prop) (initial : S) : S → Prop
  | init : Reach step initial initial
  | next {s t : S} : Reach step initial s → step s t → Reach step initial t

theorem reachInvariant {S : Type u} {step : S → S → Prop} {initial : S}
    {inv : S → Prop} (h0 : inv initial)
    (preserve : ∀ s t, inv s → step s t → inv t)
    {s : S} (trace : Reach step initial s) : inv s := by
  induction trace with
  | init => exact h0
  | next _ h ih => exact preserve _ _ ih h

namespace LeaseProtocol
structure State where
  now : Nat
  epoch : Nat
  expiry : Nat
  grantEpoch : Nat
  grantUntil : Nat
  ackEpoch : Nat
  ackUntil : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨0, 1, 5, 1, 5, 0, 0⟩

-- A worker may act only with its locally adopted, still-live grant.
def canStart (s : State) : Prop := s.now < s.grantUntil
def Invariant (s : State) : Prop :=
  (s.now < s.grantUntil → s.grantEpoch = s.epoch ∧ s.grantUntil ≤ s.expiry) ∧
  (s.now < s.ackUntil → s.ackEpoch = s.epoch ∧ s.ackUntil ≤ s.expiry)

-- Renewal is performed by the storage side; the acknowledgement can arrive
-- arbitrarily later. Claim by another worker is allowed only after expiry.
inductive Step : State → State → Prop
  | time (s : State) (t : Nat) (h : s.now ≤ t) :
      Step s {s with now := t}
  | renew (s : State) (deadline : Nat)
      (live : canStart s) (nonshrink : s.expiry ≤ deadline) :
      Step s {s with expiry := deadline, ackEpoch := s.epoch, ackUntil := deadline}
  | reclaim (s : State) (deadline : Nat)
      (expired : s.expiry ≤ s.now) (newLive : s.now < deadline) :
      Step s {s with epoch := s.epoch + 1, expiry := deadline}
  | receive (s : State) (matchEpoch : s.ackEpoch = s.grantEpoch)
      (fresh : s.now < s.ackUntil) :
      Step s {s with grantUntil := s.ackUntil, grantEpoch := s.ackEpoch, ackUntil := 0}
  | cancelAck (s : State) : Step s {s with ackUntil := 0}

theorem initOK : Invariant initial := by simp [Invariant, initial]

theorem preserves (s t : State) (hi : Invariant s) (h : Step s t) : Invariant t := by
  cases h with
  | time now monotone =>
    simp only [Invariant] at hi ⊢
    constructor
    · intro live
      exact hi.1 (by omega)
    · intro live
      exact hi.2 (by omega)
  | renew deadline live nonshrink =>
    simp only [Invariant] at hi ⊢
    constructor
    · intro fresh
      obtain ⟨he,hb⟩ := hi.1 fresh
      exact ⟨he,by omega⟩
    · intro _
      exact ⟨True.intro, Nat.le_refl _⟩
  | reclaim deadline expired newLive =>
    simp only [Invariant] at hi ⊢
    constructor
    · intro live
      obtain ⟨_,hb⟩ := hi.1 live
      omega
    · intro live
      obtain ⟨_,hb⟩ := hi.2 live
      omega
  | receive matchEpoch fresh =>
    simp only [Invariant] at hi ⊢
    constructor
    · intro live
      exact hi.2 live
    · intro impossible
      omega
  | cancelAck =>
    simp only [Invariant] at hi ⊢
    exact ⟨hi.1, by omega⟩

theorem safeStart {s : State} (h : Reach Step initial s) (admitted : canStart s) :
    s.grantEpoch = s.epoch ∧ s.now < s.expiry := by
  have inv := reachInvariant initOK preserves h
  obtain ⟨he,hb⟩ := inv.1 admitted
  exact ⟨he,by unfold canStart at admitted; omega⟩

theorem expiredAckCannotBeFresh (s : State) (h : s.ackUntil ≤ s.now) :
    ¬ s.now < s.ackUntil := by omega

-- Old ACK after a second owner has reclaimed: a generation match by itself
-- is not proof of freshness. The old ACK is still a valid historical response.
def afterRenew : State := {initial with expiry := 10, ackEpoch := 1, ackUntil := 10}
def atExpiry : State := {afterRenew with now := 10}
def otherOwner : State := {atExpiry with epoch := 2, expiry := 20}
theorem oldAckTrace : Reach Step initial otherOwner := by
  apply Reach.next (t := otherOwner) (s := atExpiry)
  · apply Reach.next (t := atExpiry) (s := afterRenew)
    · apply Reach.next (t := afterRenew) (s := initial)
      · exact Reach.init
      · exact Step.renew initial 10 (by simp [canStart,initial]) (by decide)
    · exact Step.time afterRenew 10 (by decide)
  · exact Step.reclaim atExpiry 20 (by decide) (by decide)

theorem epochOnlyAckInsufficient :
    otherOwner.ackEpoch = otherOwner.grantEpoch ∧
    otherOwner.ackUntil ≤ otherOwner.now ∧
    otherOwner.ackEpoch ≠ otherOwner.epoch := by decide
-- Storage V2 maintainer contract: renewal is an extension, not release.
-- This is the backend's mathematical deadline policy. SQL, Lua, Instant
-- and Workerd application of it are separate executable obligations.
def renewalDeadline (current now ttl : Nat) : Nat := max current (now + ttl)

theorem renewalNeverShortens (current now ttl : Nat) :
    current ≤ renewalDeadline current now ttl := Nat.le_max_left _ _

theorem zeroRenewalRetainsLiveDeadline (current now : Nat) (live : now < current) :
    renewalDeadline current now 0 = current := by
  simp [renewalDeadline, Nat.max_eq_left (Nat.le_of_lt live)]

theorem repeatedRenewalsNeverShorten (current now1 ttl1 now2 ttl2 : Nat) :
    current ≤ renewalDeadline (renewalDeadline current now1 ttl1) now2 ttl2 :=
  Nat.le_trans (renewalNeverShortens current now1 ttl1) (renewalNeverShortens _ now2 ttl2)

theorem replacementAtZeroViolatesExtension (current now : Nat) (live : now < current) :
    ¬ current ≤ now + 0 := by omega

end LeaseProtocol

namespace PollingProtocol
-- Cardinalities represent the ordered fetched stream prefix, not adjacent
-- Telegram IDs (which may have gaps). Replays do not extend the prefix.
structure State where
  fetched : Nat
  persisted : Nat
  acked : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨0,0,0⟩
def Invariant (s : State) : Prop := s.acked ≤ s.persisted ∧ s.persisted ≤ s.fetched

inductive Step : State → State → Prop
  | fetch (s : State) (n : Nat) : Step s {s with fetched := s.fetched + n}
  | storeNext (s : State) (more : s.persisted < s.fetched) :
      Step s {s with persisted := s.persisted + 1}
  | storeFails (s : State) : Step s s
  | replay (s : State) : Step s s
  | ack (s : State) (n : Nat) (monotone : s.acked ≤ n) (stored : n ≤ s.persisted) :
      Step s {s with acked := n}

theorem initOK : Invariant initial := by simp [Invariant, initial]

theorem preserves (s t : State) (hi : Invariant s) (h : Step s t) : Invariant t := by
  cases h <;> simp only [Invariant] at hi ⊢ <;> omega

theorem noAckBeyondDurable {s : State} (h : Reach Step initial s) :
    s.acked ≤ s.persisted := (reachInvariant initOK preserves h).1

theorem trackedPrefixMonotone (s t : State) (h : Step s t) :
    s.acked ≤ t.acked ∧ s.persisted ≤ t.persisted := by
  cases h <;> simp <;> omega

def threeFetched : State := ⟨3,0,0⟩
def firstStored : State := ⟨3,1,0⟩
theorem partialFailureTrace : Reach Step initial firstStored := by
  apply Reach.next (t := firstStored) (s := firstStored)
  · apply Reach.next (t := firstStored) (s := threeFetched)
    · apply Reach.next (t := threeFetched) (s := initial)
      · exact Reach.init
      · exact Step.fetch initial 3
    · exact Step.storeNext threeFetched (by decide)
  · exact Step.storeFails firstStored

theorem batchAckInsufficient : firstStored.persisted < firstStored.fetched := by decide
-- Ordinary polling uses numeric Telegram offsets only after choosing an
-- increasing sequence of distinct fresh IDs. The sorting implementation and
-- validation/refusal are runtime obligations, not assumptions about HTTP.
theorem orderedPrefixDoesNotAckUnissued (issued : Nat) (remaining : List Nat)
    (ordered : ∀ id, id ∈ remaining → issued < id) :
    ∀ id, id ∈ remaining → issued + 1 ≤ id := by
  intro id h
  exact Nat.succ_le_of_lt (ordered id h)

def discardWatermark (previous : Nat) (ids : List Nat) : Nat :=
  ids.foldl (fun w id => max w (id + 1)) previous

theorem discardWatermarkNeverRegresses (previous : Nat) (ids : List Nat) :
    previous ≤ discardWatermark previous ids := by
  induction ids generalizing previous with
  | nil => simp [discardWatermark]
  | cons id ids ih =>
    unfold discardWatermark
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem discardWatermarkCoversAll (previous : Nat) (ids : List Nat) (id : Nat)
    (h : id ∈ ids) : id + 1 ≤ discardWatermark previous ids := by
  induction ids generalizing previous with
  | nil => simp at h
  | cons head rest ih =>
    simp only [List.mem_cons] at h
    unfold discardWatermark
    simp only [List.foldl_cons]
    rcases h with rfl | hrest
    · exact Nat.le_trans (Nat.le_max_right _ _) (discardWatermarkNeverRegresses _ _)
    · exact ih _ hrest

end PollingProtocol

namespace WebhookProtocol
-- Single registration coordinator. This does not claim safety for two
-- independent processes or conditional deletion at a remote API.
structure State where
  generation : Nat
  running : Bool
  deleting : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨0,false,false⟩
def stopped (s : State) : Prop := s.running = false ∧ s.deleting = false
def Invariant (s : State) : Prop := s.deleting = true → s.running = false

inductive Step : State → State → Prop
  | start (s : State) (h : stopped s) :
      Step s {s with generation := s.generation+1, running := true}
  | requestStop (s : State) (h : s.running = true) :
      Step s {s with running := false, deleting := true}
  | receiveWhileStopping (s : State) (h : s.deleting = true) : Step s s
  | deleteComplete (s : State) (h : s.deleting = true) :
      Step s {s with deleting := false}

theorem initOK : Invariant initial := by simp [Invariant, initial]
theorem preserves (s t : State) (hi : Invariant s) (h : Step s t) : Invariant t := by
  cases h with
  | start allowed =>
    simp only [Invariant, stopped] at hi allowed ⊢
    simp [allowed.2]
  | requestStop => simp [Invariant]
  | receiveWhileStopping => exact hi
  | deleteComplete => simp [Invariant]

theorem noRestartBeforeDelete {s : State} (_h : Reach Step initial s)
    (pending : s.deleting = true) : ¬ stopped s := by
  intro ready
  exact Bool.noConfusion (pending.symm.trans ready.2)

theorem pendingNotRunning {s : State} (h : Reach Step initial s)
    (pending : s.deleting = true) : s.running = false :=
  reachInvariant initOK preserves h pending

def running : State := ⟨1,true,false⟩
def pending : State := ⟨1,false,true⟩
theorem lateDeleteTrace : Reach Step initial pending := by
  apply Reach.next (t := pending) (s := running)
  · apply Reach.next (t := running) (s := initial)
    · exact Reach.init
    · exact Step.start initial (by simp [stopped,initial])
  · exact Step.requestStop running (by decide)

theorem listenerStoppedAloneInsufficient : pending.running = false ∧ ¬ stopped pending := by simp [pending,stopped]
end WebhookProtocol

namespace DrafterProtocol
-- Abstract payload identity, separate authority at backend and local receipt.
-- An accepted attempt and lost response are distinct from definite rejection.
structure State where
  desired : Nat
  server : Nat
  receipt : Option Nat
  pending : Option Nat
  saved : Option Nat
  applied : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨0,0,some 0,none,none,false⟩
def ReceiptSound (s : State) : Prop := ∀ p, s.receipt = some p → p = s.server
def SavedSound (s : State) : Prop := s.applied = false →
  ∀ p, s.saved = some p → p = s.server
def PendingSound (s : State) : Prop := ∀ p, s.pending = some p → s.receipt = none
def AppliedSound (s : State) : Prop := s.applied = true →
  ∀ p, s.pending = some p → p = s.server
def Invariant (s : State) : Prop :=
  ReceiptSound s ∧ SavedSound s ∧ PendingSound s ∧ AppliedSound s

def canFlush (s : State) : Prop := s.receipt = some s.desired

inductive Step : State → State → Prop
  | desired (s : State) (p : Nat) : Step s {s with desired := p}
  | begin (s : State) (idle : s.pending = none) :
      Step s {s with pending := some s.desired, saved := s.receipt, receipt := none, applied := false}
  | serverApply (s : State) (p : Nat) (pending : s.pending = some p) :
      Step s {s with server := p, applied := true}
  | accept (s : State) (p : Nat) (pending : s.pending = some p)
      (applied : s.applied = true) :
      Step s {s with receipt := some p, pending := none, saved := none, applied := false}
  | reject (s : State) (p : Nat) (pending : s.pending = some p)
      (notApplied : s.applied = false) :
      Step s {s with receipt := s.saved, pending := none, saved := none, applied := false}
  | lost (s : State) (p : Nat) (pending : s.pending = some p) :
      Step s {s with receipt := none, pending := none, saved := none, applied := false}

theorem initOK : Invariant initial := by
  simp [Invariant, ReceiptSound, SavedSound, PendingSound, AppliedSound, initial]

theorem preserves (s t : State) (hi : Invariant s) (h : Step s t) : Invariant t := by
  obtain ⟨hr,hs,hp,ha⟩ := hi
  cases h with
  | desired p => exact ⟨hr,hs,hp,ha⟩
  | begin idle =>
    simpa [Invariant, ReceiptSound, SavedSound, PendingSound, AppliedSound] using hr
  | serverApply p pending =>
    have noneReceipt := hp p pending
    simp [Invariant, ReceiptSound, SavedSound, PendingSound, AppliedSound, noneReceipt, pending]
  | accept p pending applied =>
    have hserver := ha applied p pending
    simp [Invariant, ReceiptSound, SavedSound, PendingSound, AppliedSound, hserver]
  | reject p pending notApplied =>
    simpa [Invariant, ReceiptSound, SavedSound, PendingSound, AppliedSound] using hs notApplied
  | lost =>
    simp [Invariant, ReceiptSound, SavedSound, PendingSound, AppliedSound]

theorem flushIsSound {s : State} (h : Reach Step initial s) (ok : canFlush s) :
    s.desired = s.server :=
  (reachInvariant initOK preserves h).1 _ ok

def nextDesired : State := {initial with desired := 1}
def editing : State := {nextDesired with pending := some 1, saved := some 0, receipt := none}
def serverChanged : State := {editing with server := 1, applied := true}
def uncertain : State := {serverChanged with receipt := none, pending := none, saved := none, applied := false}
def backToOld : State := {uncertain with desired := 0}
theorem lostEditTrace : Reach Step initial backToOld := by
  apply Reach.next (t := backToOld) (s := uncertain)
  · apply Reach.next (t := uncertain) (s := serverChanged)
    · apply Reach.next (t := serverChanged) (s := editing)
      · apply Reach.next (t := editing) (s := nextDesired)
        · apply Reach.next (t := nextDesired) (s := initial)
          · exact Reach.init
          · exact Step.desired initial 1
        · exact Step.begin nextDesired (by decide)
      · exact Step.serverApply editing 1 (by decide)
    · exact Step.lost serverChanged 1 (by decide)
  · exact Step.desired uncertain 0

theorem staleReceiptCannotConfirm : ¬ canFlush backToOld ∧ backToOld.desired ≠ backToOld.server := by
  simp [canFlush, backToOld, uncertain, serverChanged, editing, nextDesired, initial]
end DrafterProtocol


namespace PermitProtocol
inductive Phase
  | idle | queued | buffered | delivered | started | terminal
  deriving DecidableEq, Repr
structure State where
  phase : Phase
  calls : Nat
  charged : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨.idle,0,0⟩
def Invariant (s : State) : Prop := s.charged = s.calls
-- 'charged' is irreversible budget usage, distinct from a temporary
-- reservation. A cancellation proven to precede request start retires
-- the reservation without charging.
inductive Step : State → State → Prop
  | enqueue (s : State) (h : s.phase = .idle) : Step s {s with phase := .queued}
  | buffer (s : State) (h : s.phase = .queued) : Step s {s with phase := .buffered}
  | deliver (s : State) (h : s.phase = .buffered) : Step s {s with phase := .delivered}
  | begin (s : State) (h : s.phase = .delivered) :
      Step s {s with phase := .started, calls := s.calls+1, charged := s.charged+1}
  | cancelBefore (s : State)
      (h : s.phase = .queued ∨ s.phase = .buffered ∨ s.phase = .delivered) :
      Step s {s with phase := .idle}
  | finish (s : State) (h : s.phase = .started) :
      Step s {s with phase := .terminal}
  | reset (s : State) (h : s.phase = .terminal) : Step s {s with phase := .idle}

theorem initOK : Invariant initial := by simp [Invariant,initial]
theorem preserves (s t : State) (hi : Invariant s) (h : Step s t) : Invariant t := by
  cases h <;> simp only [Invariant] at hi ⊢ <;> omega
theorem noChargeWithoutStart {s : State} (h : Reach Step initial s) :
    s.charged = s.calls := reachInvariant initOK preserves h

def queued : State := ⟨.queued,0,0⟩
def buffered : State := ⟨.buffered,0,0⟩
theorem bufferedCancellationTrace : Reach Step initial initial := by
  apply Reach.next (t := initial) (s := buffered)
  · apply Reach.next (t := buffered) (s := queued)
    · apply Reach.next (t := queued) (s := initial)
      · exact Reach.init
      · exact Step.enqueue initial rfl
    · exact Step.buffer queued rfl
  · exact Step.cancelBefore buffered (Or.inr (Or.inl rfl))

-- A plausible incorrect policy accounting a buffered grant as a started
-- operation fails the response-independent safety property.
def chargedOnCancel : State := ⟨.idle,0,1⟩
theorem chargeOnBufferedCancelInvalid : ¬ Invariant chargedOnCancel := by simp [Invariant,chargedOnCancel]
end PermitProtocol

namespace SegmentProtocol
structure State where
  segment : Nat
  ticketNext : Nat
  pending : Option Nat
  closed : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨0,0,none,false⟩
def Invariant (s : State) : Prop := ∀ n, s.pending = some n → n < s.ticketNext
def canUpdate (s : State) : Prop := s.pending = none ∧ s.closed = false

inductive Step : State → State → Prop
  | reserve (s : State) (h : canUpdate s) :
      Step s {s with pending := some s.ticketNext, ticketNext := s.ticketNext+1}
  | cancel (s : State) (n : Nat) (matching : s.pending = some n) :
      Step s {s with pending := none}
  | commit (s : State) (n : Nat) (matching : s.pending = some n) (open_ : s.closed = false) :
      Step s {s with pending := none, segment := s.segment+1}
  | close (s : State) :
      Step s {s with pending := none, closed := true}

theorem initOK : Invariant initial := by simp [Invariant,initial]
theorem preserves (s t : State) (_hi : Invariant s) (h : Step s t) : Invariant t := by
  cases h <;> simp [Invariant]

theorem pendingBeforeNextTicket {s : State} (h : Reach Step initial s)
    (n : Nat) (pending : s.pending = some n) : n < s.ticketNext :=
  reachInvariant initOK preserves h n pending

theorem cancelledBeforeAdmissionRemainsUsable (s : State) (open_ : s.closed = false) :
    canUpdate {s with pending := none} := by simp [canUpdate,open_]

theorem newTicketDiffersFromCancelled {s : State} (h : Reach Step initial s)
    (n : Nat) (pending : s.pending = some n) : n ≠ s.ticketNext := by
  have hb := pendingBeforeNextTicket h n pending
  omega

def first : State := {initial with pending := some 0, ticketNext := 1}
def cancelled : State := {first with pending := none}
def retry : State := {cancelled with pending := some 1, ticketNext := 2}
theorem cancelThenRetry : Reach Step initial retry := by
  apply Reach.next (t := retry) (s := cancelled)
  · apply Reach.next (t := cancelled) (s := first)
    · apply Reach.next (t := first) (s := initial)
      · exact Reach.init
      · exact Step.reserve initial (by simp [canUpdate,initial])
    · exact Step.cancel first 0 rfl
  · exact Step.reserve cancelled (by simp [canUpdate,cancelled,first,initial])

theorem lateTicketCannotCommit : retry.pending ≠ some 0 := by decide
end SegmentProtocol


#print axioms reachInvariant
#print axioms LeaseProtocol.initOK
#print axioms LeaseProtocol.preserves
#print axioms LeaseProtocol.safeStart
#print axioms LeaseProtocol.expiredAckCannotBeFresh
#print axioms LeaseProtocol.oldAckTrace
#print axioms LeaseProtocol.epochOnlyAckInsufficient
#print axioms LeaseProtocol.renewalNeverShortens
#print axioms LeaseProtocol.zeroRenewalRetainsLiveDeadline
#print axioms LeaseProtocol.repeatedRenewalsNeverShorten
#print axioms LeaseProtocol.replacementAtZeroViolatesExtension
#print axioms PollingProtocol.initOK
#print axioms PollingProtocol.preserves
#print axioms PollingProtocol.noAckBeyondDurable
#print axioms PollingProtocol.trackedPrefixMonotone
#print axioms PollingProtocol.partialFailureTrace
#print axioms PollingProtocol.batchAckInsufficient
#print axioms PollingProtocol.orderedPrefixDoesNotAckUnissued
#print axioms PollingProtocol.discardWatermarkNeverRegresses
#print axioms PollingProtocol.discardWatermarkCoversAll
#print axioms WebhookProtocol.initOK
#print axioms WebhookProtocol.preserves
#print axioms WebhookProtocol.noRestartBeforeDelete
#print axioms WebhookProtocol.pendingNotRunning
#print axioms WebhookProtocol.lateDeleteTrace
#print axioms WebhookProtocol.listenerStoppedAloneInsufficient
#print axioms DrafterProtocol.initOK
#print axioms DrafterProtocol.preserves
#print axioms DrafterProtocol.flushIsSound
#print axioms DrafterProtocol.lostEditTrace
#print axioms DrafterProtocol.staleReceiptCannotConfirm
#print axioms PermitProtocol.initOK
#print axioms PermitProtocol.preserves
#print axioms PermitProtocol.noChargeWithoutStart
#print axioms PermitProtocol.bufferedCancellationTrace
#print axioms PermitProtocol.chargeOnBufferedCancelInvalid
#print axioms SegmentProtocol.initOK
#print axioms SegmentProtocol.preserves
#print axioms SegmentProtocol.pendingBeforeNextTicket
#print axioms SegmentProtocol.cancelledBeforeAdmissionRemainsUsable
#print axioms SegmentProtocol.newTicketDiffersFromCancelled
#print axioms SegmentProtocol.cancelThenRetry
#print axioms SegmentProtocol.lateTicketCannotCommit
