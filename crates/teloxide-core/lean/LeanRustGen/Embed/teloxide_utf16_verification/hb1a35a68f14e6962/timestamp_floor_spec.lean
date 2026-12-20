import Aeneas
namespace timestamp_floor_spec

open Aeneas Aeneas.Std

def normalized (s : I64) (n : I32) : Prop :=
  -(2^63 : Int) < s.val ∧ -1000000000 < n.val ∧ n.val < 1000000000

def floor_seconds (s : I64) (n : I32) : I64 :=
  let z := (s.val * 1000000000 + n.val) / 1000000000
  if h : -(2^63 : Int) ≤ z ∧ z < (2^63 : Int)
  then I64.ofIntCore z h
  else 0#i64

end timestamp_floor_spec
