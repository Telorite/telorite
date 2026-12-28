import Aeneas
import Spec.DrafterConfirmation
namespace drafter_confirmation_spec

open Aeneas Aeneas.Std
def routeCode (matching retained : Bool) : U8 :=
  match Teloxide.DrafterConfirmation.route matching retained with
  | 0 => 0#u8
  | 1 => 1#u8
  | _ => 2#u8
def restoreOnRejection (rejected retained : Bool) : Bool :=
  Teloxide.DrafterConfirmation.restoreOnRejection rejected retained
def abortDeleteCode (acknowledged refused retained : Bool) : U8 :=
  match Teloxide.DrafterConfirmation.abortDeleteCode acknowledged refused retained with
  | 0 => 0#u8
  | 1 => 1#u8
  | _ => 2#u8

end drafter_confirmation_spec
