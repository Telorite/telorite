import Std
namespace ComposedContract

/-- Boolean semantic projection of a composed transition, not Rust fields.
Inputs are independently generated for every reachable raw model edge. -/
structure P where
  badBefore : Bool
  badAfter : Bool
  oldTerminal : Bool
  oldHeld : Bool
  newHeld : Bool
  completes : Bool
  exactCompletion : Bool
  grants : Bool
  grantEdge : Bool
  backend : Bool
  startEdge : Bool
  noRequest : Bool
  oldGranted : Bool
  skip : Bool
  equal : Bool
  due : Bool
  flush : Bool
  flushSound : Bool
  cleanup : Bool
  primaryStable : Bool
  prestartError : Bool
  notAttempted : Bool
  retry : Bool
  schedulerOwner : Bool
  retryCompletion : Bool
  localOwner : Bool
  monotone : Bool
  ambiguousPreview : Bool
  unknownReceipt : Bool
  wake : Bool
  wakeValid : Bool
  retryBackoff : Bool
  backoffProgress : Bool
  metricsMatch : Bool
  startedUncertainty : Bool
  startedUncertaintyExact : Bool
  schedulerAware : Bool
  deriving DecidableEq, BEq, Repr

def implies (a b : Bool) : Bool := !a || b

def stateSafe (p : P) := !p.badBefore && !p.badAfter && !p.oldTerminal && p.monotone

def permitSafe (p : P) :=
  (p.completes == (p.oldHeld && !p.newHeld)) &&
  implies p.completes p.exactCompletion &&
  (p.grants == (!p.oldHeld && p.newHeld)) &&
  (p.grants == p.grantEdge) &&
  (p.backend == p.startEdge) &&
  implies p.noRequest (p.oldGranted && !p.backend)

def previewSafe (p : P) :=
  implies p.skip (p.equal && !p.due && !p.backend) &&
  implies p.flush p.flushSound &&
  implies p.ambiguousPreview p.unknownReceipt

def cleanupSafe (p : P) :=
  implies p.cleanup p.primaryStable &&
  (implies p.prestartError (!p.backend && !p.completes && p.notAttempted) &&
    implies p.startedUncertainty p.startedUncertaintyExact)

def retrySafe (p : P) :=
  implies p.retry ((p.schedulerOwner != p.localOwner) && (p.schedulerOwner == p.retryCompletion)) &&
  implies (!p.retry) (!p.schedulerOwner && !p.localOwner) &&
  implies p.retryBackoff p.backoffProgress &&
  implies p.wake p.wakeValid

def coreValid (p : P) :=
  stateSafe p && (permitSafe p && (previewSafe p &&
  (cleanupSafe p && (retrySafe p && p.metricsMatch))))

def valid (p : P) := coreValid p && implies p.skip p.schedulerAware

theorem skipRequiresSchedulerAware (p : P) (h : valid p = true) (skip : p.skip = true) :
    p.schedulerAware = true := by
  simp [valid] at h
  have hs := h.2
  simpa [implies,skip] using hs

theorem allFamilies (p : P) (h : valid p = true) :
    stateSafe p = true ∧ permitSafe p = true ∧ previewSafe p = true ∧
    cleanupSafe p = true ∧ retrySafe p = true ∧ p.metricsMatch = true := by
  simp [valid] at h
  simpa [coreValid] using h.1

def bit (b : Bool) : Nat := if b then 1 else 0

/-- A grant and terminal local completion conserve the single active permit.
This is a proof over all admissible projection values, not the finite corpus. -/
theorem conservation (p : P) (h : valid p = true) :
    bit p.oldHeld + bit p.grants = bit p.newHeld + bit p.completes := by
  have hp := (allFamilies p h).2.1
  simp [permitSafe] at hp
  have hcomp := hp.1.1.1.1.1
  have hgrant := hp.1.1.1.2
  cases ho : p.oldHeld <;> cases hn : p.newHeld <;>
    simp [ho,hn] at hcomp hgrant <;> simp_all [bit]

theorem skipNeedsKnownAndNotDue (p : P) (h : valid p = true) (skip : p.skip = true) :
    p.equal = true ∧ p.due = false ∧ p.backend = false := by
  have hv := (allFamilies p h).2.2.1
  simp [previewSafe,implies,skip] at hv
  exact ⟨hv.1.1.1.1,hv.1.1.1.2,hv.1.1.2⟩

theorem flushNeedsSoundReceipt (p : P) (h : valid p = true) (flush : p.flush = true) :
    p.flushSound = true := by
  have hv := (allFamilies p h).2.2.1
  simp [previewSafe,implies,flush] at hv
  exact hv.1.2

theorem unknownCannotKeepReceipt (p : P) (h : valid p = true) (ambiguous : p.ambiguousPreview = true) :
    p.unknownReceipt = true := by
  have hv := (allFamilies p h).2.2.1
  simp [previewSafe,implies,ambiguous] at hv
  exact hv.2

theorem cleanupPreservesPrimary (p : P) (h : valid p = true) (cleanup : p.cleanup = true) :
    p.primaryStable = true := by
  have hv := (allFamilies p h).2.2.2.1
  simp [cleanupSafe,implies,cleanup] at hv
  exact hv.1

theorem preStartNotAttempted (p : P) (h : valid p = true) (pre : p.prestartError = true) :
    p.backend = false ∧ p.completes = false ∧ p.notAttempted = true := by
  have hv := (allFamilies p h).2.2.2.1
  simp [cleanupSafe,implies,pre] at hv
  exact ⟨hv.2.1.1.1,hv.2.1.1.2,hv.2.1.2⟩

theorem startedUncertaintyIsExact (p : P) (h : valid p = true)
    (started : p.startedUncertainty = true) : p.startedUncertaintyExact = true := by
  have hv := (allFamilies p h).2.2.2.1
  simp [cleanupSafe,implies,started] at hv
  exact hv.2.2

theorem noRequestRequiresPreStart (p : P) (h : valid p = true) (no : p.noRequest = true) :
    p.oldGranted = true ∧ p.backend = false := by
  have hv := (allFamilies p h).2.1
  simp [permitSafe,implies,no] at hv
  exact hv.2

theorem retryOwnershipExclusive (p : P) (h : valid p = true) (retry : p.retry = true) :
    p.schedulerOwner ≠ p.localOwner ∧ p.schedulerOwner = p.retryCompletion := by
  have hv := (allFamilies p h).2.2.2.2.1
  simp [retrySafe,implies,retry] at hv
  exact hv.1.1

theorem retryBackoffProgress (p : P) (h : valid p = true) (backoff : p.retryBackoff = true) :
    p.backoffProgress = true := by
  have hv := (allFamilies p h).2.2.2.2.1
  simp [retrySafe,implies,backoff] at hv
  exact hv.1.2

theorem noEarlyWake (p : P) (h : valid p = true) (wake : p.wake = true) :
    p.wakeValid = true := by
  have hv := (allFamilies p h).2.2.2.2.1
  simp [retrySafe,implies,wake] at hv
  exact hv.2

/-- An abstract machine links each projected cut to the held/terminal/valid
state of the previous cut and accumulates local permit accounting.
The next terminal flag is supplied by the full transition model; we do not
infer a full state machine from the projection alone. -/
structure Machine where
  wellformed : Bool
  terminal : Bool
  held : Bool
  granted : Nat
  completed : Nat
  deriving DecidableEq, BEq, Repr

def initial : Machine := ⟨true,false,false,0,0⟩

def advance (s : Machine) (p : P) (nextTerminal : Bool) : Machine :=
  ⟨!p.badAfter,nextTerminal,p.newHeld,s.granted+bit p.grants,s.completed+bit p.completes⟩

inductive Step : Machine → P → Machine → Prop where
  | admitted (s : Machine) (p : P) (nextTerminal : Bool)
      (safe : valid p = true)
      (oldOK : s.wellformed = !p.badBefore) (oldTerminal : s.terminal = p.oldTerminal)
      (held : s.held = p.oldHeld) :
      Step s p (advance s p nextTerminal)

def MachineInv (s : Machine) : Prop :=
  s.wellformed = true ∧ s.granted = s.completed + bit s.held

theorem initialInv : MachineInv initial := by simp [MachineInv,initial,bit]

theorem stepValid {s t : Machine} {p : P} (h : Step s p t) :
    valid p = true := by cases h; assumption

theorem stepPreserves {s t : Machine} {p : P} (h : Step s p t)
    (hi : MachineInv s) : MachineInv t := by
  cases h with
  | admitted nextTerminal safe oldOK oldTerminal held =>
    have hs := (allFamilies p safe).1
    have hc := conservation p safe
    simp [stateSafe] at hs
    rcases hi with ⟨_,hi⟩
    simp [MachineInv,advance,hs.1.1.2]
    rw [held] at hi
    omega

theorem terminalCannotStep {s t : Machine} {p : P} (h : Step s p t)
    (terminal : s.terminal = true) : False := by
  cases h with
  | admitted _ safe _ oldTerminal _ =>
    have hs := (allFamilies p safe).1
    simp [stateSafe] at hs
    have hfalse := hs.1.2
    rw [← oldTerminal] at hfalse
    simp [terminal] at hfalse

inductive History : Machine → List P → Machine → Prop where
  | empty (s : Machine) : History s [] s
  | cons {s t q : Machine} {p : P} {rest : List P} :
      Step s p t → History t rest q → History s (p::rest) q

theorem arbitraryFiniteHistory {s t : Machine} {ps : List P}
    (h : History s ps t) (init : MachineInv s) : MachineInv t := by
  induction h with
  | empty => exact init
  | cons one rest ih => exact ih (stepPreserves one init)

theorem historyAllFamilies {s t : Machine} {ps : List P} (h : History s ps t) :
    ∀ p ∈ ps, valid p = true := by
  induction h with
  | empty => simp
  | cons one rest ih =>
    intro p hp
    simp at hp
    rcases hp with rfl | hin
    · exact stepValid one
    · exact ih p hin

theorem initialHistoryConservation {t : Machine} {ps : List P}
    (h : History initial ps t) : t.granted = t.completed + bit t.held :=
  (arbitraryFiniteHistory h initialInv).2

#print axioms skipRequiresSchedulerAware
#print axioms allFamilies
#print axioms conservation
#print axioms skipNeedsKnownAndNotDue
#print axioms flushNeedsSoundReceipt
#print axioms unknownCannotKeepReceipt
#print axioms cleanupPreservesPrimary
#print axioms preStartNotAttempted
#print axioms startedUncertaintyIsExact
#print axioms noRequestRequiresPreStart
#print axioms retryOwnershipExclusive
#print axioms retryBackoffProgress
#print axioms noEarlyWake
#print axioms initialInv
#print axioms stepValid
#print axioms stepPreserves
#print axioms terminalCannotStep
#print axioms arbitraryFiniteHistory
#print axioms historyAllFamilies
#print axioms initialHistoryConservation

def decode (s : String) : Option P := do
  let cs := s.toList
  if cs.any (fun c => c != '0' && c != '1') || cs.length != 37 then none else
    let bs := cs.map (· == '1')
    let b (i : Nat) := bs[i]?.getD false
    some ⟨b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9,b 10,b 11,b 12,b 13,b 14,b 15,b 16,b 17,b 18,b 19,b 20,b 21,b 22,b 23,b 24,b 25,b 26,b 27,b 28,b 29,b 30,b 31,b 32,b 33,b 34,b 35,b 36⟩

def verifyProjection : IO Unit := do
  let text ← IO.FS.readFile "projection.tsv"
  let mut seen : Std.HashSet String := {}
  let mut total := 0
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [bits,count] =>
      if seen.contains bits then throw (IO.userError s!"duplicate projection {bits}")
      seen := seen.insert bits
      match decode bits,count.toNat? with
      | some p,some n =>
        if n == 0 then throw (IO.userError "zero count")
        if !valid p then throw (IO.userError s!"invalid projection {bits}")
        total := total+n
      | _,_ => throw (IO.userError s!"invalid projection row {line}")
    | _ => throw (IO.userError s!"invalid projection fields {line}")
  IO.println s!"Lean projection checker: {seen.size} unique rows; {total} represented raw valid edges; all passed"

end ComposedContract

def main : IO Unit := ComposedContract.verifyProjection
