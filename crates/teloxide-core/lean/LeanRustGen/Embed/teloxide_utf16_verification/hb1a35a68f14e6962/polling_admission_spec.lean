import Aeneas
import Spec.PollingAdmission
namespace polling_admission_spec

open Aeneas Aeneas.Std

def after_event (phase event : U8) : U8 :=
  Teloxide.PollingAdmission.afterEvent phase event

def may_continue (phase : U8) (ownedFuture : Bool) : Bool :=
  Teloxide.PollingAdmission.mayContinue phase ownedFuture

def strictly_increasing (previous candidate : I64) : Bool :=
  Teloxide.PollingAdmission.strictlyIncreasing previous candidate

def offset_after (previous candidate : I64) (confirmed : Bool) : I64 :=
  Teloxide.PollingAdmission.offsetAfter previous candidate confirmed

def ack_offset (phase : U8) (admitted : I64) : Option I64 :=
  Teloxide.PollingAdmission.ackOffset phase admitted

end polling_admission_spec
