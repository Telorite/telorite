import Std
namespace CleanupContract

inductive Primary
  | succeeded | failed | cancelled
  deriving DecidableEq, BEq, Repr

inductive Disposition
  | schedulerRefused | admissionExpired | backendTimedOut | succeeded | backendRejected
  deriving DecidableEq, BEq, Repr

inductive Certainty
  | notAttempted | uncertainDelivery | confirmed | definiteRejection
  deriving DecidableEq, BEq, Repr

inductive Phase
  | waiting | started | terminal (d : Disposition)
  deriving DecidableEq, BEq, Repr

structure State where
  primary : Primary
  phase : Phase
  deriving DecidableEq, BEq, Repr

def certainty : Disposition → Certainty
  | .schedulerRefused | .admissionExpired => .notAttempted
  | .backendTimedOut => .uncertainDelivery
  | .succeeded => .confirmed
  | .backendRejected => .definiteRejection

structure Observation where
  primary : Primary
  disposition : Disposition
  certainty : Certainty
  deriving DecidableEq, BEq, Repr

def terminalObservation (s : State) : Option Observation :=
  match s.phase with
  | .terminal d => some ⟨s.primary,d,certainty d⟩
  | _ => none

/-- Logical per-terminal-event metric deltas (not actual delivery/collector
counts). Timeout after request start is the only modeled backend timeout. -/
structure Deltas where
  refusal : Nat
  admissionExpiry : Nat
  backendTimeout : Nat
  notAttempted : Nat
  uncertain : Nat
  confirmed : Nat
  rejected : Nat
  deriving DecidableEq, BEq, Repr

def deltas : Disposition → Deltas
  | .schedulerRefused => ⟨1,0,0,1,0,0,0⟩
  | .admissionExpired => ⟨0,1,0,1,0,0,0⟩
  | .backendTimedOut => ⟨0,0,1,0,1,0,0⟩
  | .succeeded => ⟨0,0,0,0,0,1,0⟩
  | .backendRejected => ⟨0,0,0,0,0,0,1⟩

/-- Real request-start evidence is an explicit boundary; queue/admission
waiting does not count as an actual request. -/
inductive Action
  | start | refuse | admissionTimeout | backendTimeout | success | backendReject
  deriving DecidableEq, BEq, Repr

inductive Step : State → Action → State → Prop where
  | start (s : State) (h : s.phase = .waiting) :
      Step s .start {s with phase := .started}
  | refuse (s : State) (h : s.phase = .waiting) :
      Step s .refuse {s with phase := .terminal .schedulerRefused}
  | admissionTimeout (s : State) (h : s.phase = .waiting) :
      Step s .admissionTimeout {s with phase := .terminal .admissionExpired}
  | backendTimeout (s : State) (h : s.phase = .started) :
      Step s .backendTimeout {s with phase := .terminal .backendTimedOut}
  | success (s : State) (h : s.phase = .started) :
      Step s .success {s with phase := .terminal .succeeded}
  | backendReject (s : State) (h : s.phase = .started) :
      Step s .backendReject {s with phase := .terminal .backendRejected}

theorem primaryPreserved {s t : State} {a : Action} (h : Step s a t) :
    t.primary = s.primary := by cases h <;> rfl

theorem terminalStable {s t : State} {a : Action} {d : Disposition}
    (terminal : s.phase = .terminal d) : ¬ Step s a t := by
  intro h; cases h <;> simp_all

theorem preStartRefusalExact {s t : State} (h : Step s .refuse t) :
    s.phase = .waiting ∧
    terminalObservation t = some ⟨s.primary,.schedulerRefused,.notAttempted⟩ := by cases h; simp_all [terminalObservation,certainty]

theorem preStartExpiryExact {s t : State} (h : Step s .admissionTimeout t) :
    s.phase = .waiting ∧
    terminalObservation t = some ⟨s.primary,.admissionExpired,.notAttempted⟩ := by cases h; simp_all [terminalObservation,certainty]

theorem backendTimeoutExact {s t : State} (h : Step s .backendTimeout t) :
    s.phase = .started ∧
    terminalObservation t = some ⟨s.primary,.backendTimedOut,.uncertainDelivery⟩ := by cases h; simp_all [terminalObservation,certainty]

theorem waitingNoBackendTimeout {s t : State} (waiting : s.phase = .waiting) :
    ¬ Step s .backendTimeout t := by intro h; cases h; simp_all

theorem startedNoAdmissionExpiry {s t : State} (started : s.phase = .started) :
    ¬ Step s .admissionTimeout t := by intro h; cases h; simp_all

theorem classificationExclusive (d : Disposition) :
    (deltas d).notAttempted + (deltas d).uncertain +
    (deltas d).confirmed + (deltas d).rejected = 1 := by cases d <;> decide

theorem preStartMetricsExact (d : Disposition)
    (h : d = .schedulerRefused ∨ d = .admissionExpired) :
    (deltas d).notAttempted = 1 ∧ (deltas d).backendTimeout = 0 ∧
    (deltas d).uncertain = 0 ∧ (deltas d).refusal + (deltas d).admissionExpiry = 1 := by
  rcases h with rfl | rfl <;> decide

theorem startedTimeoutMetricsExact :
    deltas .backendTimedOut = ⟨0,0,1,0,1,0,0⟩ := rfl

/-- This is the local *attempted* terminal event at entry to terminal state;
not a guarantee an observer receives or stores that event. -/
def attemptedObservation (s t : State) : Option Observation :=
  if (terminalObservation s).isSome then none else terminalObservation t

theorem startNoTerminalNotice {s t : State} (h : Step s .start t) :
    attemptedObservation s t = none := by cases h; simp_all [attemptedObservation,terminalObservation]

theorem terminalNoticeMatches {s t : State} {a : Action} {o : Observation}
    (h : Step s a t) (notice : attemptedObservation s t = some o) :
    terminalObservation t = some o ∧ o.primary = s.primary := by
  cases h <;> simp_all [attemptedObservation,terminalObservation,certainty] <;>
    subst o <;> simp

theorem terminalNoSecondAttempt (s t : State) (d : Disposition)
    (h : s.phase = .terminal d) :
    attemptedObservation s t = none := by simp [attemptedObservation,terminalObservation,h]

def attemptedDeltas (s t : State) : Option Deltas :=
  (attemptedObservation s t).map (fun n => deltas n.disposition)

theorem refusalDeltaExact {s t : State} (h : Step s .refuse t) :
    attemptedDeltas s t = some ⟨1,0,0,1,0,0,0⟩ := by
  cases h; simp_all [attemptedDeltas,attemptedObservation,terminalObservation,deltas,certainty]

theorem expiryDeltaExact {s t : State} (h : Step s .admissionTimeout t) :
    attemptedDeltas s t = some ⟨0,1,0,1,0,0,0⟩ := by
  cases h; simp_all [attemptedDeltas,attemptedObservation,terminalObservation,deltas,certainty]

theorem timeoutDeltaExact {s t : State} (h : Step s .backendTimeout t) :
    attemptedDeltas s t = some ⟨0,0,1,0,1,0,0⟩ := by
  cases h; simp_all [attemptedDeltas,attemptedObservation,terminalObservation,deltas,certainty]

theorem terminalNoSecondDelta (s t : State) (d : Disposition)
    (h : s.phase = .terminal d) : attemptedDeltas s t = none := by
  simp [attemptedDeltas,terminalNoSecondAttempt s t d h]

#print axioms primaryPreserved
#print axioms terminalStable
#print axioms preStartRefusalExact
#print axioms preStartExpiryExact
#print axioms backendTimeoutExact
#print axioms waitingNoBackendTimeout
#print axioms startedNoAdmissionExpiry
#print axioms classificationExclusive
#print axioms preStartMetricsExact
#print axioms startedTimeoutMetricsExact
#print axioms startNoTerminalNotice
#print axioms terminalNoticeMatches
#print axioms terminalNoSecondAttempt
#print axioms refusalDeltaExact
#print axioms expiryDeltaExact
#print axioms timeoutDeltaExact
#print axioms terminalNoSecondDelta
end CleanupContract
