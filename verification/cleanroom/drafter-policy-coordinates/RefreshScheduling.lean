import Std
namespace RefreshScheduling

inductive Receipt
  | absent | confirmed | unknown
  deriving DecidableEq, BEq, Repr
inductive Phase
  | ready | busy | terminal
  deriving DecidableEq, BEq, Repr
structure State where
  now : Nat
  expires : Bool
  receipt : Receipt
  dirty : Bool
  coalesceAt : Nat
  refreshAt : Nat
  minAt : Nat
  retryAt : Nat
  phase : Phase
  deriving DecidableEq, BEq, Repr

inductive Decision
  | refreshDue | dirtyPreview | waitUntil (deadline : Nat)
  | idle | busy | closed
  deriving DecidableEq, BEq, Repr

def gateAt (s : State) := max s.minAt s.retryAt
def refreshEligibility (s : State) : Option Nat :=
  if s.expires && s.receipt == .confirmed then some (max s.refreshAt (gateAt s)) else none
def dirtyEligibility (s : State) : Option Nat :=
  if s.dirty then some (max s.coalesceAt (gateAt s)) else none

def readyAt (n : Nat) : Option Nat → Bool
  | some d => decide (d ≤ n)
  | none => false

def nextOf : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def schedule (s : State) : Decision :=
  match s.phase with
  | .terminal => .closed
  | .busy => .busy
  | .ready =>
    let refresh := refreshEligibility s
    let dirty := dirtyEligibility s
    if readyAt s.now refresh then .refreshDue else
    if readyAt s.now dirty then .dirtyPreview else
    match nextOf refresh dirty with
    | none => .idle
    | some d => .waitUntil d

/-- Proposed maintenance precedence: dirty coalescing never overrides an
already actionable periodic confirmed-refresh obligation. Independent gates
still apply; this specifies an intent, not which revision payload to render. -/
theorem dueUngatedRefresh (s : State) (phase : s.phase = .ready)
    (expiring : s.expires = true) (confirmed : s.receipt = .confirmed)
    (due : s.refreshAt ≤ s.now) (minOpen : s.minAt ≤ s.now) (retryOpen : s.retryAt ≤ s.now) :
    schedule s = .refreshDue := by
  have hready : max s.refreshAt (max s.minAt s.retryAt) ≤ s.now := by omega
  simp [schedule,phase,refreshEligibility,gateAt,readyAt,expiring,confirmed,
    show (Receipt.confirmed == Receipt.confirmed) = true from rfl,hready]

theorem dirtyCoalescingCannotDelayDue (s : State) (phase : s.phase = .ready)
    (expiring : s.expires = true) (confirmed : s.receipt = .confirmed)
    (due : s.refreshAt ≤ s.now) (minOpen : s.minAt ≤ s.now) (retryOpen : s.retryAt ≤ s.now)
    (_dirty : s.dirty = true) (_coalescing : s.now < s.coalesceAt) :
    schedule s = .refreshDue := dueUngatedRefresh s phase expiring confirmed due minOpen retryOpen

theorem coincidentDirtyDueSingleIntent (s : State) (phase : s.phase = .ready)
    (expiring : s.expires = true) (confirmed : s.receipt = .confirmed)
    (due : s.refreshAt ≤ s.now) (minOpen : s.minAt ≤ s.now) (retryOpen : s.retryAt ≤ s.now)
    (_dirty : s.dirty = true) (_coalesced : s.coalesceAt ≤ s.now) :
    schedule s = .refreshDue := dueUngatedRefresh s phase expiring confirmed due minOpen retryOpen

/-- A long future dirty coalesce must not hide an earlier maintenance wake.
This is a logical deadline calculation, not actual Tokio wake liveness. -/
theorem futureWatchdogWake (s : State) (phase : s.phase = .ready)
    (expiring : s.expires = true) (confirmed : s.receipt = .confirmed)
    (dirty : s.dirty = true) (before : s.now < s.refreshAt)
    (coalesceLater : s.refreshAt ≤ s.coalesceAt)
    (minOpenByRefresh : s.minAt ≤ s.refreshAt) (retryOpenByRefresh : s.retryAt ≤ s.refreshAt) :
    schedule s = .waitUntil s.refreshAt := by
  have hg : gateAt s ≤ s.refreshAt := by unfold gateAt; omega
  have hc : gateAt s ≤ s.coalesceAt := Nat.le_trans hg coalesceLater
  have hdirty : s.now < s.coalesceAt := Nat.lt_of_lt_of_le before coalesceLater
  simp [schedule,phase,refreshEligibility,dirtyEligibility,readyAt,nextOf,
        expiring,confirmed,dirty,show (Receipt.confirmed == Receipt.confirmed) = true from rfl,
        Nat.max_eq_left hg,Nat.max_eq_left hc,Nat.not_le.mpr before,Nat.not_le.mpr hdirty,
        Nat.min_eq_left coalesceLater]

theorem futureDirtyEarlierWake (s : State) (phase : s.phase = .ready)
    (expiring : s.expires = true) (confirmed : s.receipt = .confirmed)
    (dirty : s.dirty = true) (before : s.now < s.coalesceAt)
    (refreshLater : s.coalesceAt ≤ s.refreshAt)
    (minOpenByCoalesce : s.minAt ≤ s.coalesceAt) (retryOpenByCoalesce : s.retryAt ≤ s.coalesceAt) :
    schedule s = .waitUntil s.coalesceAt := by
  have hg : gateAt s ≤ s.coalesceAt := by unfold gateAt; omega
  have hr : gateAt s ≤ s.refreshAt := Nat.le_trans hg refreshLater
  have hrefresh : s.now < s.refreshAt := Nat.lt_of_lt_of_le before refreshLater
  simp [schedule,phase,refreshEligibility,dirtyEligibility,readyAt,nextOf,
        expiring,confirmed,dirty,show (Receipt.confirmed == Receipt.confirmed) = true from rfl,
        Nat.max_eq_left hg,Nat.max_eq_left hr,Nat.not_le.mpr before,Nat.not_le.mpr hrefresh,
        Nat.min_eq_right refreshLater]

theorem dirtyReadyBeforeRefresh (s : State) (phase : s.phase = .ready)
    (expiring : s.expires = true) (confirmed : s.receipt = .confirmed)
    (dirty : s.dirty = true) (coalesced : s.coalesceAt ≤ s.now)
    (beforeRefresh : s.now < s.refreshAt) (minOpen : s.minAt ≤ s.now) (retryOpen : s.retryAt ≤ s.now) :
    schedule s = .dirtyPreview := by
  have hg : gateAt s ≤ s.now := by unfold gateAt; omega
  have hd : max s.coalesceAt (gateAt s) ≤ s.now := by omega
  have hr : s.now < max s.refreshAt (gateAt s) := Nat.lt_of_lt_of_le beforeRefresh (Nat.le_max_left _ _)
  simp [schedule,phase,refreshEligibility,dirtyEligibility,readyAt,
        expiring,confirmed,dirty,show (Receipt.confirmed == Receipt.confirmed) = true from rfl,
        hd,Nat.not_le.mpr hr]

theorem dueButGateClosed (s : State) (phase : s.phase = .ready)
    (expiring : s.expires = true) (confirmed : s.receipt = .confirmed)
    (due : s.refreshAt ≤ s.now) (closed : s.now < gateAt s) :
    schedule s = .waitUntil (gateAt s) := by
  have hr : s.refreshAt ≤ gateAt s := Nat.le_trans due (Nat.le_of_lt closed)
  have hc : s.now < max s.coalesceAt (gateAt s) := Nat.lt_of_lt_of_le closed (Nat.le_max_right _ _)
  have hm : gateAt s ≤ max s.coalesceAt (gateAt s) := Nat.le_max_right _ _
  cases hd : s.dirty <;>
    simp [schedule,phase,refreshEligibility,dirtyEligibility,readyAt,nextOf,
      expiring,confirmed,hd,show (Receipt.confirmed == Receipt.confirmed) = true from rfl,
      Nat.max_eq_right hr,Nat.not_le.mpr closed,Nat.not_le.mpr hc,Nat.min_eq_left hm]

theorem noMaintenanceAbsentOrUnknown (s : State)
    (h : s.receipt = .absent ∨ s.receipt = .unknown) : refreshEligibility s = none := by
  rcases h with ha | hu
  · simp [refreshEligibility,ha,show (Receipt.absent == Receipt.confirmed) = false from rfl]
  · simp [refreshEligibility,hu,show (Receipt.unknown == Receipt.confirmed) = false from rfl]

theorem noMaintenanceNonExpiring (s : State) (h : s.expires = false) :
    refreshEligibility s = none := by simp [refreshEligibility,h]

theorem dirtyWithoutRefreshCoalesces (s : State) (phase : s.phase = .ready)
    (noRefresh : refreshEligibility s = none) (dirty : s.dirty = true)
    (coalescing : s.now < s.coalesceAt) :
    schedule s = .waitUntil (max s.coalesceAt (gateAt s)) := by
  have ht := Nat.lt_of_lt_of_le coalescing (Nat.le_max_left s.coalesceAt (gateAt s))
  simp [schedule,phase,noRefresh,dirtyEligibility,readyAt,nextOf,dirty,Nat.not_le.mpr ht]

theorem independentGateFloor (s : State) :
    s.minAt ≤ gateAt s ∧ s.retryAt ≤ gateAt s :=
  ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩

theorem closedNoAction (s : State) (h : s.phase = .terminal) :
    schedule s = .closed := by simp [schedule,h]

theorem busyNoNewAction (s : State) (h : s.phase = .busy) :
    schedule s = .busy := by simp [schedule,h]

#print axioms dueUngatedRefresh
#print axioms dirtyCoalescingCannotDelayDue
#print axioms coincidentDirtyDueSingleIntent
#print axioms futureWatchdogWake
#print axioms futureDirtyEarlierWake
#print axioms dirtyReadyBeforeRefresh
#print axioms dueButGateClosed
#print axioms noMaintenanceAbsentOrUnknown
#print axioms noMaintenanceNonExpiring
#print axioms dirtyWithoutRefreshCoalesces
#print axioms independentGateFloor
#print axioms closedNoAction
#print axioms busyNoNewAction
end RefreshScheduling
