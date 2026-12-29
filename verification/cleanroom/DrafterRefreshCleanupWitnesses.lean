import DrafterRefreshContract
import DrafterCleanupStageContract

namespace PreviewWitnesses
open RefreshContract

-- Equal ordinary preview, periodic before due, exactly due and overdue.
def ordinary : State := ⟨20,0,10,false,true,.ready⟩
def beforeDue : State := ⟨9,0,10,true,true,.ready⟩
def exactDue : State := ⟨10,0,10,true,true,.ready⟩
def overdue : State := ⟨25,0,10,true,true,.ready⟩
def unequalOrdinary : State := ⟨20,0,10,false,false,.ready⟩
def exactStarted : State := ⟨10,0,10,true,true,.requesting⟩
def exactBackoff : State := ⟨10,0,10,true,true,.backoff 13⟩
def exactTerminal : State := ⟨10,0,10,true,true,.terminal⟩
def exactConfirmed : State := ⟨10,10,10,true,true,.ready⟩
def untilBackoff : State := ⟨13,0,10,true,true,.backoff 13⟩
def woke : State := ⟨13,0,10,true,true,.ready⟩
def retryStarted : State := ⟨13,0,10,true,true,.requesting⟩
def uncertainParked : State := ⟨13,0,10,true,true,.backoff 17⟩
def retryTerminal : State := ⟨13,0,10,true,true,.terminal⟩

example : Decide ordinary .skipEqual ordinary := Decide.skip ordinary rfl rfl (by simp [due,ordinary])
example : Decide beforeDue .skipEqual beforeDue := Decide.skip beforeDue rfl rfl (by simp [due,beforeDue])
example : ¬ Decide exactDue .skipEqual exactDue := dueCannotSkip (by simp [due,exactDue])
example : ¬ Decide overdue .skipEqual overdue := dueCannotSkip (by simp [due,overdue])
example : ∀ t, ¬ Decide unequalOrdinary .skipEqual t := by
  intro t h
  have h' := (equalSkipNeedsNoRefresh h).1
  simp [unequalOrdinary] at h'
example : Decide exactDue .backendStarted exactStarted :=
  Decide.request exactDue rfl (by exact Or.inl (by simp [due,exactDue]))
example : Decide exactDue (.explicitBackoff 13) exactBackoff :=
  Decide.defer exactDue 13 rfl (by exact Or.inl (by simp [due,exactDue])) (by decide)
example : Decide exactDue .terminal exactTerminal :=
  Decide.terminate exactDue rfl (by exact Or.inl (by simp [due,exactDue]))
example : ∀ t, ¬ Decide exactDue (.explicitBackoff 10) t := by
  intro t h; cases h; simp [exactDue] at *
example : ∀ q o, ¬ Decide exactStarted o q := by
  intro q o h
  have h' := decisionRequiresReady h
  simp [exactStarted] at h'
example : ∀ q o, ¬ Decide exactBackoff o q := by
  intro q o h
  have h' := decisionRequiresReady h
  simp [exactBackoff] at h'
example : ¬ Timer exactBackoff ⟨10,0,10,true,true,.ready⟩ := by
  intro h
  have h' := noEarlyBackoffWake (s := exactBackoff) (d := 13) rfl (by decide) h
  contradiction
example : Timer exactBackoff untilBackoff := Timer.tick exactBackoff 13 (by decide)
example : Timer untilBackoff woke := Timer.wake untilBackoff 13 rfl (by decide)
example : Decide woke .backendStarted retryStarted :=
  Decide.request woke rfl (by exact Or.inl (by simp [due,woke]))
example : Receive exactStarted .confirmed exactConfirmed :=
  Receive.confirm exactStarted rfl (by decide) (by decide)
example : ¬ due exactConfirmed := confirmedClearsDue (Receive.confirm exactStarted rfl (by decide) (by decide))
example : Decide exactConfirmed .skipEqual exactConfirmed :=
  Decide.skip exactConfirmed rfl rfl (by simp [due,exactConfirmed])
example : Receive retryStarted (.uncertain 17) uncertainParked :=
  Receive.uncertain retryStarted 17 rfl (by decide)
example : Receive retryStarted (.retry 17) uncertainParked :=
  Receive.retry retryStarted 17 rfl (by decide)
example : Receive retryStarted .failedTerminal retryTerminal :=
  Receive.fail retryStarted rfl
example : uncertainParked.lastConfirmed = 0 := rfl
example : due uncertainParked := by simp [due,uncertainParked]
example : ∀ t, ¬ Receive retryStarted (.uncertain 13) t := by intro t h; cases h; simp [retryStarted] at *
example : Timer beforeDue exactDue := Timer.tick beforeDue 10 (by decide)
example : ¬ Decide exactTerminal .backendStarted exactStarted := by
  intro h; have h' := decisionRequiresReady h; simp [exactTerminal] at h'

end PreviewWitnesses

namespace CleanupWitnesses
open CleanupContract

def waiting : State := ⟨.succeeded,.waiting⟩
def refused : State := ⟨.succeeded,.terminal .schedulerRefused⟩
def expired : State := ⟨.succeeded,.terminal .admissionExpired⟩
def started : State := ⟨.succeeded,.started⟩
def timeout : State := ⟨.succeeded,.terminal .backendTimedOut⟩
def completed : State := ⟨.succeeded,.terminal .succeeded⟩
def rejected : State := ⟨.succeeded,.terminal .backendRejected⟩

example : Step waiting .refuse refused := Step.refuse waiting rfl
example : Step waiting .admissionTimeout expired := Step.admissionTimeout waiting rfl
example : Step waiting .start started := Step.start waiting rfl
example : Step started .backendTimeout timeout := Step.backendTimeout started rfl
example : Step started .success completed := Step.success started rfl
example : Step started .backendReject rejected := Step.backendReject started rfl
example : ¬ Step waiting .backendTimeout timeout := waitingNoBackendTimeout rfl
example : ¬ Step started .admissionTimeout expired := startedNoAdmissionExpiry rfl
example : ∀ t, ¬ Step started .refuse t := by intro t h; cases h; simp [started] at *
example : ∀ t a, ¬ Step refused a t := by intro t a; exact terminalStable rfl
example : ∀ t a, ¬ Step timeout a t := by intro t a; exact terminalStable rfl
example : attemptedObservation waiting started = none := rfl
example : attemptedObservation waiting refused = some ⟨.succeeded,.schedulerRefused,.notAttempted⟩ := rfl
example : attemptedObservation waiting expired = some ⟨.succeeded,.admissionExpired,.notAttempted⟩ := rfl
example : attemptedObservation started timeout = some ⟨.succeeded,.backendTimedOut,.uncertainDelivery⟩ := rfl
example : attemptedObservation started completed = some ⟨.succeeded,.succeeded,.confirmed⟩ := rfl
example : attemptedObservation started rejected = some ⟨.succeeded,.backendRejected,.definiteRejection⟩ := rfl
example : attemptedObservation timeout timeout = none := rfl
example : attemptedObservation refused refused = none := rfl
example : deltas .schedulerRefused = ⟨1,0,0,1,0,0,0⟩ := rfl
example : deltas .admissionExpired = ⟨0,1,0,1,0,0,0⟩ := rfl
example : deltas .backendTimedOut = ⟨0,0,1,0,1,0,0⟩ := rfl
example : deltas .succeeded = ⟨0,0,0,0,0,1,0⟩ := rfl
example : deltas .backendRejected = ⟨0,0,0,0,0,0,1⟩ := rfl

-- Primary failure/cancellation does not turn cleanup admission refusal into
-- backend failure, and cleanup timeout does not overwrite primary outcome.
def failedWaiting : State := ⟨.failed,.waiting⟩
def failedRefused : State := ⟨.failed,.terminal .schedulerRefused⟩
def cancelledStarted : State := ⟨.cancelled,.started⟩
def cancelledTimeout : State := ⟨.cancelled,.terminal .backendTimedOut⟩
example : Step failedWaiting .refuse failedRefused := Step.refuse failedWaiting rfl
example : attemptedObservation failedWaiting failedRefused = some ⟨.failed,.schedulerRefused,.notAttempted⟩ := rfl
example : Step cancelledStarted .backendTimeout cancelledTimeout := Step.backendTimeout cancelledStarted rfl
example : attemptedObservation cancelledStarted cancelledTimeout = some ⟨.cancelled,.backendTimedOut,.uncertainDelivery⟩ := rfl

end CleanupWitnesses
