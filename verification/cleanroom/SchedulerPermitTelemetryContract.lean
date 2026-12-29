import Std
namespace Supplement

/-- Two fresh, never-reused synthetic tickets, one ingress and backlog slot,
and a fixed epoch with two independently bounded weighted scopes. -/
inductive Phase
  | absent | ingress | pending | reserved | started
  | withdrawn | superseded | refusedBacklog | closed | noRequest | uncertain | completed
  deriving DecidableEq, BEq, Repr

open Phase

def granted : Phase → Bool
  | reserved | started | uncertain | completed => true
  | _ => false

def held : Phase → Bool
  | reserved | started => true
  | _ => false

def terminal : Phase → Bool
  | withdrawn | superseded | refusedBacklog | closed | noRequest | uncertain | completed => true
  | _ => false

def retiredPermit : Phase → Bool
  | noRequest | uncertain | completed => true
  | _ => false

structure State where
  accepting : Bool := true
  a : Phase := .absent
  b : Phase := .absent
  deriving DecidableEq, BEq, Repr

inductive Ticket where | a | b
  deriving DecidableEq, BEq, Repr

def phase (s : State) : Ticket → Phase
  | .a => s.a | .b => s.b

def put (s : State) (t : Ticket) (p : Phase) : State :=
  match t with | .a => {s with a := p} | .b => {s with b := p}

def other : Ticket → Ticket
  | .a => .b | .b => .a

def bit (p : Bool) : Nat := if p then 1 else 0
def ingressCount (s : State) := bit (s.a == ingress) + bit (s.b == ingress)
def pendingCount (s : State) := bit (s.a == pending) + bit (s.b == pending)
def globalDebit (s : State) := bit (granted s.a) + bit (granted s.b)
def scopedDebit (s : State) := bit (granted s.a) + 2 * bit (granted s.b)
def valid (s : State) : Bool :=
  ingressCount s <= 1 && pendingCount s <= 1 &&
  globalDebit s <= 2 && scopedDebit s <= 2

inductive Action
  | offer | accept | grant | start | cancel | noReq | finish
  deriving DecidableEq, BEq, Repr

/-- Cancellation before grant withdraws without debit. Explicit local no-request
proof refunds a reserved grant. Generic post-grant cancel remains uncertain and
charged; the latter does not assert an actual transport invocation. -/
def next : Action → Phase → Option Phase
  | .offer, absent => some ingress
  | .accept, ingress => some pending
  | .grant, pending => some reserved
  | .start, reserved => some started
  | .cancel, ingress | .cancel, pending => some withdrawn
  | .cancel, reserved | .cancel, started => some uncertain
  | .noReq, reserved => some noRequest
  | .finish, started => some completed
  | _, _ => none

def admissionAction : Action → Bool
  | .offer | .accept | .grant => true
  | _ => false

inductive Reply
  | applied | closed | queueFull | blocked | ignored
  deriving DecidableEq, BEq, Repr

/-- Actor-level atomic transaction: the full candidate must satisfy both scope
bounds and the ingress/backlog bounds; a blocked grant is unchanged.
QueueFull at actor acceptance retires the consumed ingress command. -/
def single (s : State) (t : Ticket) (act : Action) : State × Reply :=
  if !s.accepting && admissionAction act then (s,.closed) else
  match next act (phase s t) with
  | none => (s,.ignored)
  | some p =>
    let q := put s t p
    if valid q then (q,.applied) else
      if act == .accept then (put s t refusedBacklog,.queueFull) else
        (s, if act == .grant then .blocked else .queueFull)

/-- Latest-wins matches a known pending key in this bounded toy. It retires old
and admits new together; no growth at backlog capacity. -/
def replace (s : State) (t : Ticket) : State × Reply :=
  if !s.accepting then (s,.closed) else
  if phase s t == ingress && phase s (other t) == pending then
    let q := put (put s (other t) superseded) t pending
    if valid q then (q,.applied) else (s,.queueFull)
  else (s,.ignored)

def closePhase : Phase → Phase
  | ingress | pending => closed
  | p => p

def shutdown (s : State) : State :=
  ⟨false,closePhase s.a,closePhase s.b⟩

theorem put_refused_safe (s : State) (t : Ticket) (h : valid s = true) :
    valid (put s t refusedBacklog) = true := by
  cases s with
  | mk o a b =>
    cases t
    · cases b <;> rfl
    · cases a <;> rfl

theorem single_preserves (s : State) (t : Ticket) (act : Action)
    (h : valid s = true) : valid (single s t act).1 = true := by
  by_cases hc : (!s.accepting && admissionAction act) = true
  · simp [single,hc,h]
  · cases hn : next act (phase s t) with
    | none => simp [single,hc,hn,h]
    | some p =>
      by_cases hv : valid (put s t p) = true
      · simp [single,hc,hn,hv]
      · by_cases ha : (act == .accept) = true <;>
          simp [single,hc,hn,hv,ha,h,put_refused_safe s t h]

theorem grant_refusal_no_partial (s : State) (t : Ticket)
    (h : (single s t .grant).2 ≠ .applied) : (single s t .grant).1 = s := by
  by_cases hc : (!s.accepting && admissionAction .grant) = true
  · simp [single,hc]
  · cases hn : next .grant (phase s t) with
    | none => simp [single,hc,hn]
    | some p =>
      by_cases hv : valid (put s t p) = true
      · simp [single,hc,hn,hv] at h
      · simp [single,hc,hn,hv,show (Action.grant == Action.accept) = false from rfl,show (Action.grant == Action.grant) = true from rfl]

theorem backlog_refusal_retires_ingress (s : State) (t : Ticket)
    (open_ : s.accepting = true) (source : phase s t = ingress)
    (full : valid (put s t pending) = false) :
    single s t .accept = (put s t refusedBacklog,.queueFull) := by
  simp [single,open_,source,full,next,admissionAction,show (Action.accept == Action.accept) = true from rfl]

theorem replace_preserves (s : State) (t : Ticket) (h : valid s = true) :
    valid (replace s t).1 = true := by
  by_cases hc : (!s.accepting) = true
  · simp [replace,hc,h]
  · by_cases hm : (phase s t == ingress && phase s (other t) == pending) = true
    · by_cases hv : valid (put (put s (other t) superseded) t pending) = true <;>
        simp [replace,hc,hm,hv,h]
    · simp [replace,hc,hm,h]

theorem no_admission_after_shutdown (s : State) (t : Ticket) (act : Action)
    (h : admissionAction act = true) :
    single (shutdown s) t act = (shutdown s,.closed) := by
  simp [single,shutdown,h]

theorem replace_after_shutdown (s : State) (t : Ticket) :
    replace (shutdown s) t = (shutdown s,.closed) := rfl

theorem close_keeps_debit (p : Phase) :
    granted (closePhase p) = granted p := by cases p <;> rfl
theorem close_keeps_permit (p : Phase) :
    held (closePhase p) = held p := by cases p <;> rfl
theorem close_no_queued (p : Phase) :
    (closePhase p != ingress) && (closePhase p != pending) = true := by
  cases p <;> decide
theorem close_terminal_waiter (p : Phase) (h : p = ingress ∨ p = pending) :
    closePhase p = closed := by rcases h with rfl | rfl <;> rfl

theorem shutdown_preserves (s : State) (h : valid s = true) :
    valid (shutdown s) = true := by
  have hi (p : Phase) : bit (closePhase p == ingress) = 0 := by
    cases p <;> decide
  have hp (p : Phase) : bit (closePhase p == pending) = 0 := by
    cases p <;> decide
  simp [shutdown,valid,ingressCount,pendingCount,globalDebit,scopedDebit,
    hi,hp,close_keeps_debit]
  simp [valid] at h
  exact ⟨h.1.2,h.2⟩

theorem shutdown_keeps_debits (s : State) :
    globalDebit (shutdown s) = globalDebit s ∧ scopedDebit (shutdown s) = scopedDebit s := by
  simp [globalDebit,scopedDebit,shutdown,close_keeps_debit]
theorem shutdown_keeps_inflight (s : State) (t : Ticket) :
    held (phase (shutdown s) t) = held (phase s t) := by
  cases t <;> exact close_keeps_permit _
theorem terminal_absorbing (p : Phase) (act : Action) (h : terminal p = true) :
    next act p = none := by cases p <;> cases act <;> simp_all [terminal,next]

theorem terminal_single_stutters (s : State) (t : Ticket) (act : Action)
    (h : terminal (phase s t) = true) : (single s t act).1 = s := by
  by_cases hc : (!s.accepting && admissionAction act) = true
  · simp [single,hc]
  · simp [single,hc,terminal_absorbing _ _ h]

theorem terminal_shutdown_stable (p : Phase) (h : terminal p = true) :
    closePhase p = p := by cases p <;> simp_all [terminal,closePhase]

theorem release_only_once (p q : Phase) (act : Action)
    (h : next act p = some q) (released : retiredPermit q = true) :
    held p = true ∧ terminal q = true := by
  cases p <;> cases act <;> simp [next] at h <;> subst q <;> simp [retiredPermit,held,terminal] at *

theorem no_request_refunds :
    next .noReq reserved = some noRequest ∧ granted reserved = true ∧
    granted noRequest = false ∧ held noRequest = false := by decide

theorem pending_cancel_no_debit :
    next .cancel pending = some withdrawn ∧ granted pending = false ∧
    granted withdrawn = false ∧ held withdrawn = false := by decide

theorem uncertain_keeps_debit (p : Phase) (h : p = reserved ∨ p = started) :
    next .cancel p = some uncertain ∧ granted p = true ∧
    granted uncertain = true ∧ held uncertain = false := by
  rcases h with rfl | rfl <;> decide

/-- Diagnostic handoff: a truthful event is attempted using its original
correlation; on overflow it is dropped (not retried, no actor-state change). -/
inductive Outcome
  | success | noRequest | cancelledAfterGrant
  deriving DecidableEq, BEq, Repr
inductive NoticeKind
  | enqueued | granted | started | completed (outcome : Outcome)
  deriving DecidableEq, BEq, Repr
structure Notice where
  ticket : Ticket
  correlation : Option Nat
  kind : NoticeKind
  deriving DecidableEq, BEq, Repr

def noticeKind (act : Action) (before : Phase) : Option NoticeKind :=
  match act with
  | .accept => some .enqueued
  | .grant => some .granted
  | .start => some .started
  | .noReq => some (.completed .noRequest)
  | .finish => some (.completed .success)
  | .cancel => if held before then some (.completed .cancelledAfterGrant) else none
  | .offer => none

def attemptedNotice (s : State) (t : Ticket) (act : Action) (corr : Option Nat) :
    Option Notice :=
  if (single s t act).2 = .applied then
    (noticeKind act (phase s t)).map (fun k => ⟨t,corr,k⟩)
  else none

theorem refused_no_notice (s : State) (t : Ticket) (act : Action) (corr : Option Nat)
    (h : (single s t act).2 ≠ .applied) :
    attemptedNotice s t act corr = none := by simp [attemptedNotice,h]

theorem grant_notice_iff (s : State) (t : Ticket) (corr : Option Nat) :
    attemptedNotice s t .grant corr = some ⟨t,corr,.granted⟩ ↔
    (single s t .grant).2 = .applied := by
  by_cases h : (single s t .grant).2 = .applied <;>
    simp [attemptedNotice,h,noticeKind]

theorem notice_preserves_correlation (s : State) (t : Ticket) (act : Action)
    (corr : Option Nat) (n : Notice)
    (h : attemptedNotice s t act corr = some n) :
    n.ticket = t ∧ n.correlation = corr ∧ (single s t act).2 = .applied := by
  by_cases ha : (single s t act).2 = .applied
  · cases hn : noticeKind act (phase s t) with
    | none => simp [attemptedNotice,ha,hn] at h
    | some k =>
      simp [attemptedNotice,ha,hn] at h
      subst n
      simp [ha]
  · simp [attemptedNotice,ha] at h

/-- Immutable correlation registry for the two synthetic tickets. Mutating
IDs across the lifecycle is not an allowed abstract operation. -/
def registryCorrelation (r : Option Nat × Option Nat) : Ticket → Option Nat
  | .a => r.1 | .b => r.2

def noticeFor (r : Option Nat × Option Nat) (s : State) (t : Ticket) (act : Action) :
    Option Notice := attemptedNotice s t act (registryCorrelation r t)

theorem notice_lifetime_correlation (r : Option Nat × Option Nat)
    (s q : State) (t : Ticket) (act act' : Action) (n n' : Notice)
    (h : noticeFor r s t act = some n) (h' : noticeFor r q t act' = some n') :
    n.correlation = n'.correlation := by
  have hn := notice_preserves_correlation s t act (registryCorrelation r t) n h
  have hn' := notice_preserves_correlation q t act' (registryCorrelation r t) n' h'
  exact hn.2.1.trans hn'.2.1.symm

def handoff (buffer : List Notice) (capacity : Nat) (notice : Notice) :
    List Notice × Bool :=
  if buffer.length < capacity then (buffer ++ [notice],true) else (buffer,false)

theorem handoff_full_drop_newest (b : List Notice) (cap : Nat) (n : Notice)
    (h : cap ≤ b.length) : handoff b cap n = (b,false) := by
  simp [handoff, Nat.not_lt.mpr h]
theorem handoff_success_exact (b : List Notice) (cap : Nat) (n : Notice)
    (h : b.length < cap) : handoff b cap n = (b ++ [n],true) := by
  simp [handoff,h]
theorem handoff_bounded (b : List Notice) (cap : Nat) (n : Notice)
    (h : b.length ≤ cap) : (handoff b cap n).1.length ≤ cap := by
  unfold handoff
  split <;> simp_all <;> omega

/-- Consumer failure is abstractly ignored, so no feedback can alter actor
state. Runtime exception/panic isolation requires separate evidence. -/
def consumeNotice (s : State) (_callbackSucceeded : Bool) : State := s
theorem callback_no_feedback (s : State) (success : Bool) :
    consumeNotice s success = s := rfl

#print axioms single_preserves
#print axioms grant_refusal_no_partial
#print axioms backlog_refusal_retires_ingress
#print axioms replace_preserves
#print axioms no_admission_after_shutdown
#print axioms replace_after_shutdown
#print axioms shutdown_preserves
#print axioms shutdown_keeps_debits
#print axioms shutdown_keeps_inflight
#print axioms close_terminal_waiter
#print axioms terminal_absorbing
#print axioms terminal_single_stutters
#print axioms terminal_shutdown_stable
#print axioms release_only_once
#print axioms no_request_refunds
#print axioms pending_cancel_no_debit
#print axioms uncertain_keeps_debit
#print axioms refused_no_notice
#print axioms grant_notice_iff
#print axioms notice_preserves_correlation
#print axioms notice_lifetime_correlation
#print axioms handoff_full_drop_newest
#print axioms handoff_success_exact
#print axioms handoff_bounded
#print axioms callback_no_feedback
end Supplement
