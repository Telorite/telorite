import Std

/-! Clean-room contract. No implementation under test is imported.
    A full Unicode database is NOT embedded in Lean. UCD functions are inputs;
    their laws are separate obligations checked by data outside this file.
    This file gives a computable key formula and a candidate literal matcher. -/
namespace CleanroomUnicode

abbrev Text := List Nat

def scalar (x : Nat) : Bool :=
  x <= 0x10ffff && !(0xd800 <= x && x <= 0xdfff)

def scalarText (s : Text) : Bool := s.all scalar

structure UnicodeOps where
  nfd : Text → Text
  fullCaseFold : Text → Text

-- Unicode 17.0, Core Specification chapter 3, D145:
-- canonical caseless matching uses this NFD key.
def key (u : UnicodeOps) (s : Text) : Text :=
  u.nfd (u.fullCaseFold (u.nfd s))

def canonicalEq (u : UnicodeOps) (a b : Text) : Prop :=
  u.nfd a = u.nfd b

def canonicalCaselessEq (u : UnicodeOps) (a b : Text) : Prop :=
  key u a = key u b

-- These are conformance obligations for a supplied UCD backend.
-- They are NOT asserted as axioms and the theorem below is conditional.
structure UCDLaws (u : UnicodeOps) : Prop where
  nfdIdempotent : ∀ s, scalarText s = true → u.nfd (u.nfd s) = u.nfd s
  nfdScalar : ∀ s, scalarText s = true → scalarText (u.nfd s) = true
  keyIdempotent : ∀ s, scalarText s = true → key u (key u s) = key u s
  keyScalar : ∀ s, scalarText s = true → scalarText (key u s) = true

theorem canonical_implies_caseless (u : UnicodeOps) (a b : Text)
    (h : canonicalEq u a b) : canonicalCaselessEq u a b := by
  unfold canonicalEq at h
  unfold canonicalCaselessEq key
  rw [h]

theorem normalize_twice (u : UnicodeOps) (laws : UCDLaws u)
    (s : Text) (h : scalarText s = true) :
    key u (key u s) = key u s :=
  laws.keyIdempotent s h

-- Explicit optional application policy, NOT a Unicode conformance rule:
-- contiguous normalized scalar substring; empty patterns invalid; all
-- punctuation, format characters, variation selectors, marks and emoji remain.
-- A match is allowed inside a grapheme cluster or casefold expansion.
def startsWith : Text → Text → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, h :: hs => (p == h) && startsWith ps hs

def contains (p : Text) : Text → Bool
  | [] => p.isEmpty
  | h :: hs => startsWith p (h :: hs) || contains p hs

def validPrepared (p : Text) : Bool := !p.isEmpty && scalarText p

def preparedMatch (h p : Text) : Bool :=
  scalarText h && validPrepared p && contains p h

def rawMatch (u : UnicodeOps) (h p : Text) : Bool :=
  scalarText h && scalarText p && preparedMatch (key u h) (key u p)

theorem raw_prepared_agree (u : UnicodeOps) (h p : Text)
    (hh : scalarText h = true) (hp : scalarText p = true) :
    rawMatch u h p = preparedMatch (key u h) (key u p) := by
  simp [rawMatch, hh, hp]

theorem empty_pattern_rejected (h : Text) :
    preparedMatch h [] = false := by
  simp [preparedMatch, validPrepared]

theorem stable_reprepare (u : UnicodeOps) (laws : UCDLaws u)
    (h p : Text) (hh : scalarText h = true) (hp : scalarText p = true) :
    preparedMatch (key u (key u h)) (key u (key u p)) =
      preparedMatch (key u h) (key u p) := by
  rw [laws.keyIdempotent h hh, laws.keyIdempotent p hp]

-- All examples are PREPARED code-point sequences. Unicode conversion is tested
-- in the separately version-pinned data oracle, not inferred here.
example : preparedMatch [0x61,0x2d,0x62] [0x61,0x62] = false := by decide
example : preparedMatch [0x61,0x200d,0x62] [0x61,0x62] = false := by decide
example : preparedMatch [0x61,0x301,0x62] [0x301] = true := by decide
example : preparedMatch [0x301,0x61] [0x301,0x61] = true := by decide
example : preparedMatch [0x1f469,0x200d,0x1f52c] [0x1f52c] = true := by decide
example : preparedMatch [0x73,0x73] [0x73] = true := by decide
example : preparedMatch [0x65,0x308] [0x65] = true := by decide
example : preparedMatch [0x61] [] = false := by decide
example : preparedMatch [0xd800] [0xd800] = false := by decide

end CleanroomUnicode
