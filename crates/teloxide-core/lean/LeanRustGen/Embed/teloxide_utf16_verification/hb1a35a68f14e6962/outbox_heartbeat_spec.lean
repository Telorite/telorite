import Aeneas
import Spec.OutboxHeartbeat
namespace outbox_heartbeat_spec

open Aeneas Aeneas.Std

def admit (candidate : Option U64) (roundingFits : Bool) : Option U64 :=
  Teloxide.OutboxHeartbeat.admit candidate roundingFits

def terminalOutcome (reply : Option U64) (renewalFailure : U64) : U64 :=
  Teloxide.OutboxHeartbeat.terminalOutcome reply renewalFailure

def executorAdmitted (sameFence wallUnexpired localUnexpired : Bool) : Bool :=
  Teloxide.OutboxHeartbeat.executorAdmitted sameFence wallUnexpired localUnexpired

def executorPollRetained (previouslyOpen wallUnexpired localUnexpired : Bool) : Bool :=
  Teloxide.OutboxHeartbeat.executorPollRetained previouslyOpen wallUnexpired localUnexpired

end outbox_heartbeat_spec
