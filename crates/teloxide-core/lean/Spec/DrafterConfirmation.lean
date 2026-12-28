import Spec.AxiomAudit

namespace Teloxide.DrafterConfirmation

/-- A known matching payload permits skipping duplicate preview delivery.
Only a matching payload with a retained response permits a full output. -/
def route (matching retained : Bool) : Nat :=
  match matching, retained with
  | false, _ => 0
  | true, false => 1
  | true, true => 2

@[utf16_audit]
theorem unknown_never_reused (retained : Bool) : route false retained = 0 := by
  cases retained <;> rfl

@[utf16_audit]
theorem payload_only_no_output : route true false = 1 := rfl

@[utf16_audit]
theorem matching_response_reusable : route true true = 2 := rfl

/-- A mutation may recover previous payload eligibility only after a
known non-attempt or definite rejection, not an ambiguous outcome.
A full output additionally requires a matching retained receipt. -/
def restoreOnRejection (rejected retained : Bool) : Bool :=
  match rejected with
  | false => false
  | true => retained

@[utf16_audit]
theorem no_restore_on_unknown (retained : Bool) :
    restoreOnRejection false retained = false := rfl

@[utf16_audit]
theorem no_restore_without_receipt (rejected : Bool) :
    restoreOnRejection rejected false = false := by cases rejected <;> rfl

@[utf16_audit]
theorem matching_receipt_survives_rejection :
    restoreOnRejection true true = true := rfl

end Teloxide.DrafterConfirmation
