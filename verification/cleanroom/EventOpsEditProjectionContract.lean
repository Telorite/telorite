/-- Parties on observed message/reply. A sender chat is not a user. -/
inductive Party where
  | user (id : Nat) | senderChat | absent
  deriving DecidableEq, Repr

def Party.userProjection : Party → Option Nat
  | .user id => some id
  | .senderChat | .absent => none

inductive EventKind where
  | created | edited
  deriving DecidableEq, Repr

/-- The only editor observation admitted by this Telegram event contract.
Original author and editor are intentionally distinct roles. -/
inductive EditorObservation where
  | notIndependentlyObserved
  deriving DecidableEq, Repr

structure Observation where
  kind : EventKind
  originalAuthor : Party
  replyTarget : Party
  nonemptyCommand : Bool
  validShape : Bool

structure Edge where
  sender : Nat
  recipient : Nat
  deriving DecidableEq, Repr

def distinctReply (author target : Party) : Option Edge :=
  match author.userProjection, target.userProjection with
  | some a, some t => if a = t then none else some ⟨a,t⟩
  | _, _ => none

structure Normalized where
  actor : Option Nat
  target : Option Nat
  editor : EditorObservation
  replyOther : Bool
  interaction : Option Edge
  kind : EventKind
  deriving DecidableEq, Repr

/-- Public projection retains observable relationship separately from event
eligibility for recording a new communication. -/
def normalize (obs : Observation) : Normalized :=
  let relation := distinctReply obs.originalAuthor obs.replyTarget
  let edge := match obs.kind with
    | .edited => none
    | .created => if obs.validShape && obs.nonemptyCommand then relation else none
  ⟨obs.originalAuthor.userProjection, obs.replyTarget.userProjection,
    .notIndependentlyObserved, relation.isSome, edge, obs.kind⟩

theorem edit_projection (a t : Party) (cmd valid : Bool) :
    let n := normalize ⟨.edited, a,t,cmd,valid⟩
    n.actor = a.userProjection ∧ n.target = t.userProjection ∧
    n.replyOther = (distinctReply a t).isSome ∧
    n.editor = .notIndependentlyObserved ∧ n.kind = .edited ∧
    n.interaction = none := by
  simp [normalize]

theorem edit_no_interaction (a t : Party) (cmd valid : Bool) :
    (normalize ⟨.edited, a,t,cmd,valid⟩).interaction = none := rfl

theorem edit_distinct_relation (a t : Nat) (cmd valid : Bool) (different : a ≠ t) :
    let n := normalize ⟨.edited,.user a,.user t,cmd,valid⟩
    n.actor = some a ∧ n.target = some t ∧ n.replyOther = true ∧
    n.interaction = none := by
  simp [normalize,distinctReply,Party.userProjection,different]

theorem created_distinct_allowed (a t : Nat) (different : a ≠ t) :
    (normalize ⟨.created,.user a,.user t,true,true⟩).interaction = some ⟨a,t⟩ := by
  simp [normalize, distinctReply, Party.userProjection, different]

theorem created_empty_denied (a t : Party) (valid : Bool) :
    (normalize ⟨.created,a,t,false,valid⟩).interaction = none := by
  cases valid <;> rfl

theorem created_invalid_denied (a t : Party) (cmd : Bool) :
    (normalize ⟨.created,a,t,cmd,false⟩).interaction = none := rfl

theorem self_keeps_target_denies_interaction (k : EventKind) (a : Nat) (cmd valid : Bool) :
    let n := normalize ⟨k,.user a,.user a,cmd,valid⟩
    n.actor = some a ∧ n.target = some a ∧ n.replyOther = false ∧
    n.interaction = none := by
  cases k <;> cases cmd <;> cases valid <;> simp [normalize,distinctReply,Party.userProjection]

theorem anonymous_author_denied (k : EventKind) (t : Party) (cmd valid : Bool) :
    let n := normalize ⟨k,.senderChat,t,cmd,valid⟩
    n.actor = none ∧ n.target = t.userProjection ∧ n.replyOther = false ∧
    n.interaction = none := by
  cases k <;> cases cmd <;> cases valid <;> simp [normalize,distinctReply,Party.userProjection]

theorem anonymous_target_denied (k : EventKind) (a : Party) (cmd valid : Bool) :
    let n := normalize ⟨k,a,.senderChat,cmd,valid⟩
    n.actor = a.userProjection ∧ n.target = none ∧ n.replyOther = false ∧
    n.interaction = none := by
  cases a <;> cases k <;> cases cmd <;> cases valid <;> simp [normalize,distinctReply,Party.userProjection]

/-- Event subscriber is independent of interaction admission. -/
def editSubscriber (subscribed : Bool) (n : Normalized) : Bool :=
  subscribed && n.kind == .edited

theorem subscribed_edit_usable (a t : Party) (cmd valid : Bool) :
    editSubscriber true (normalize ⟨.edited,a,t,cmd,valid⟩) = true := rfl

#print axioms edit_projection
#print axioms edit_no_interaction
#print axioms edit_distinct_relation
#print axioms created_distinct_allowed
#print axioms created_empty_denied
#print axioms created_invalid_denied
#print axioms self_keeps_target_denies_interaction
#print axioms anonymous_author_denied
#print axioms anonymous_target_denied
#print axioms subscribed_edit_usable

theorem interaction_exact (k : EventKind) (a t : Party) (cmd valid : Bool) (e : Edge) :
    (normalize ⟨k,a,t,cmd,valid⟩).interaction = some e ↔
    k = .created ∧ cmd = true ∧ valid = true ∧
    a = .user e.sender ∧ t = .user e.recipient ∧ e.sender ≠ e.recipient := by
  cases k <;> cases a <;> cases t <;> cases cmd <;> cases valid <;>
    simp [normalize, distinctReply, Party.userProjection]
  constructor
  · rintro ⟨hne, rfl⟩
    exact ⟨rfl, rfl, hne⟩
  · rintro ⟨ha, ht, hne⟩
    cases e
    simp_all

#print axioms interaction_exact
