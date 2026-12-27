import Aeneas
import Spec.AxiomAudit

/-! Independent local owner policy. Numeric phase/event types are the
production adapter's internal encoding. The confirmed Boolean is a
storage-provided result, NOT a proof of storage or network effects.
A pending generation without its owned future and any interrupted poll
cannot continue. The ack is the admitted offset, not a remote receipt. -/
namespace Teloxide.PollingAdmission

open Aeneas Aeneas.Std

def idle : U8 := 0#u8
def pending : U8 := 1#u8
def failed : U8 := 2#u8
def invalidBatch : U8 := 3#u8
def polling : U8 := 4#u8

/-- Semantic transitions grouped by owner phase, independently from the
production event guards. Unknown state/event pairs do not change state. -/
def afterEvent (phase event : U8) : U8 :=
  if phase = idle then
    if event = 0#u8 then pending
    else if event = 5#u8 then invalidBatch else phase
  else if phase = pending then
    if event = 1#u8 then polling
    else if event = 4#u8 then failed else phase
  else if phase = polling then
    if event = 2#u8 then pending
    else if event = 3#u8 then idle
    else if event = 4#u8 then failed else phase
  else phase

def mayContinue (phase : U8) (ownedFuture : Bool) : Bool :=
  if ownedFuture then decide (phase = pending) else decide (phase = idle)

def strictlyIncreasing (previous candidate : I64) : Bool :=
  decide (previous.val < candidate.val)

def offsetAfter (previous candidate : I64) (confirmed : Bool) : I64 :=
  match confirmed with
  | true => candidate
  | false => previous

def ackOffset (phase : U8) (admitted : I64) : Option I64 :=
  if phase = idle then some admitted else none

@[utf16_audit]
theorem failed_absorbing (event : U8) : afterEvent failed event = failed := by
  simp [afterEvent, failed, idle, pending, polling]

@[utf16_audit]
theorem invalid_batch_absorbing (event : U8) : afterEvent invalidBatch event = invalidBatch := by
  simp [afterEvent, invalidBatch, idle, pending, polling]

@[utf16_audit]
theorem dropped_pending_refuses : mayContinue pending false = false := by
  decide

@[utf16_audit]
theorem interrupted_poll_refuses (ownedFuture : Bool) : mayContinue polling ownedFuture = false := by
  cases ownedFuture <;> decide

@[utf16_audit]
theorem fresh_idle_allows : mayContinue idle false = true := by
  decide

@[utf16_audit]
theorem unconfirmed_preserves (previous candidate : I64) :
    offsetAfter previous candidate false = previous := rfl

@[utf16_audit]
theorem confirmed_advances (previous candidate : I64) :
    offsetAfter previous candidate true = candidate := rfl

@[utf16_audit]
theorem strict_acceptance (previous candidate : I64) :
    strictlyIncreasing previous candidate = true ↔ previous.val < candidate.val := by
  simp [strictlyIncreasing]

@[utf16_audit]
theorem ack_exact (phase : U8) (watermark ack : I64)
    (h : ackOffset phase watermark = some ack) : phase = idle ∧ ack = watermark := by
  by_cases hphase : phase = idle
  · simp [ackOffset, hphase] at h
    exact ⟨hphase, h.symm⟩
  · simp [ackOffset, hphase] at h

@[utf16_audit]
theorem non_idle_no_ack (phase : U8) (watermark : I64) (h : phase ≠ idle) :
    ackOffset phase watermark = none := by
  simp [ackOffset, h]

@[utf16_audit]
theorem unconfirmed_cannot_raise_ack (phase : U8) (previous candidate : I64) :
    ackOffset phase (offsetAfter previous candidate false) = ackOffset phase previous := rfl

/-- Abstract admitted prefix fold. Each candidate is paired with an actual
confirmed-commit observation; a pending/unconfirmed suffix is represented
by false observations. Not a scheduler or remote Telegram trace. -/
def prefixStep (watermark : I64) (event : I64 × Bool) : I64 :=
  offsetAfter watermark event.1 event.2

@[utf16_audit]
theorem unconfirmed_suffix_preserves (watermark : I64) (candidates : List I64) :
    (candidates.map fun id => (id, false)).foldl prefixStep watermark = watermark := by
  induction candidates with
  | nil => rfl
  | cons head tail ih => simp [prefixStep, offsetAfter, List.foldl_cons, ih]

/-- Exact received-batch order condition: first relative to the prior
admitted offset and all consecutive pairs. The Rust slice iteration is
outside extraction; each comparison uses the linked pure predicate. -/
def orderedFrom (previous : Int) : List Int → Prop
  | [] => True
  | next :: rest => previous < next ∧ orderedFrom next rest

@[utf16_audit]
theorem ordered_first (previous first : Int) (rest : List Int)
    (h : orderedFrom previous (first :: rest)) : previous < first := h.1

@[utf16_audit]
theorem ordered_every_offset_after (previous : Int) (batch : List Int)
    (h : orderedFrom previous batch) (id : Int) (member : id ∈ batch) : previous < id := by
  induction batch generalizing previous with
  | nil => simp at member
  | cons first tail ih =>
    have order : previous < first ∧ orderedFrom first tail := h
    rcases List.mem_cons.mp member with same | rest
    · simpa [same] using order.1
    · exact lt_trans order.1 (ih first order.2 rest)

end Teloxide.PollingAdmission
