import Lean

namespace DocContract

inductive Presence where
  | required | optional | unknown
  deriving DecidableEq, Repr

inductive WireType where
  | str | integer | number | bool | trueOnly | falseOnly | unknown
  | reference (name : String)
  | array (element : WireType)
  | union (alternatives : List WireType)
  deriving Repr

structure Field where
  name : String
  presence : Presence
  ty : WireType
  deriving Repr

def RequiredPresent (fields : List Field) (actual : List String) : Prop :=
  ∀ f ∈ fields, f.presence = .required → f.name ∈ actual

-- Type acceptance is intentionally supplied by a separate wire adapter.
-- References do not encode role semantics, e.g. User is not "human".
def KnownTypes (accepts : WireType → String → Prop)
    (fields : List Field) (actual : List (String × String)) : Prop :=
  ∀ f ∈ fields, ∀ pair ∈ actual, pair.1 = f.name →
    (match f.ty with | .unknown => True | _ => accepts f.ty pair.2)

-- Optionality never establishes arbitrary cross-field co-existence,
-- nor whether a missing or present optional field is semantically valid.
theorem required_member (fields : List Field) (actual : List String)
    (f : Field) (member : f ∈ fields) (required : f.presence = .required)
    (h : RequiredPresent fields actual) : f.name ∈ actual :=
  h f member required

end DocContract
