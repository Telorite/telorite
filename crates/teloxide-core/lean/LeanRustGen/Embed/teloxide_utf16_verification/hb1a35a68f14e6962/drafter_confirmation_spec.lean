import Aeneas
import Spec.DrafterConfirmation
namespace drafter_confirmation_spec

open Aeneas Aeneas.Std
def flushScopeCode (sameSegment targetDelivered : Bool) : U8 :=
  match Teloxide.DrafterConfirmation.flushScopeCode sameSegment targetDelivered with
  | 0 => 0#u8
  | 1 => 1#u8
  | _ => 2#u8
def routeCode (matching retained : Bool) : U8 :=
  match Teloxide.DrafterConfirmation.route matching retained with
  | 0 => 0#u8
  | 1 => 1#u8
  | _ => 2#u8
def restoreOnRejection (rejected retained : Bool) : Bool :=
  Teloxide.DrafterConfirmation.restoreOnRejection rejected retained
def mayCheckLocalPreviewNoop (scheduling refresh : Bool) : Bool :=
  Teloxide.DrafterConfirmation.mayCheckLocalPreviewNoop scheduling refresh
def terminalCutoffCode (observed possibleEffect rejected : Bool) : U8 :=
  match Teloxide.DrafterConfirmation.terminalCutoffCode observed possibleEffect rejected with
  | 0 => 0#u8
  | 1 => 1#u8
  | 2 => 2#u8
  | _ => 3#u8

def rateLimitRetryCode (definiteNoEffect exhausted : Bool) : U8 :=
  match Teloxide.DrafterConfirmation.rateLimitRetryCode definiteNoEffect exhausted with
  | 0 => 0#u8
  | 1 => 1#u8
  | _ => 2#u8
def abortDeleteCode (acknowledged refused retained : Bool) : U8 :=
  match Teloxide.DrafterConfirmation.abortDeleteCode acknowledged refused retained with
  | 0 => 0#u8
  | 1 => 1#u8
  | _ => 2#u8

end drafter_confirmation_spec
