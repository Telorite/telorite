import Aeneas
import Spec.DrafterFailureStreak
namespace drafter_preview_failure_spec

open Aeneas Aeneas.Std
open Teloxide.DrafterFailureStreak
def countAfter (current : U32) (confirmed : Bool) : U32 :=
  U32.ofNatCore (represented (2^32 - 1)
    (countStep current.val (if confirmed then .confirmed .backend else .retryableFailure)))
    (by unfold represented; change min _ (2^32 - 1) < 2^32; omega)
def limitReached (count : U32) (limit : Option U32) : Bool :=
  cutoff (limit.map (fun h => h.val)) count.val

end drafter_preview_failure_spec
