import Std

namespace TelegramCleanroom

-- IDs have deliberately separate constructor tags. The same number is not
-- evidence that a chat and a user are the same principal.
inductive Principal where
  | unknown
  | user (id : Int)
  | chat (id : Int)
  deriving DecidableEq, Repr

structure Sender where
  fromUser : Option Int
  senderChat : Option Int
  deriving DecidableEq, Repr

def principal (s : Sender) : Principal :=
  match s.senderChat, s.fromUser with
  | some c, _ => .chat c
  | none, some u => .user u
  | none, none => .unknown

structure MessageKey where
  chatId : Int
  messageId : Nat
  deriving DecidableEq, Repr

-- Zero has no durable identity (ephemeral or not yet sent).
def key (c : Int) (m : Nat) : Option MessageKey :=
  if m = 0 then none else some ⟨c,m⟩

structure Message where
  chatId : Int
  messageId : Nat
  sender : Sender
  replySender : Option Sender
  deriving DecidableEq, Repr

inductive Event where
  | posted (m : Message)
  | edited (m : Message)
  | reaction (c : Int) (m : Nat) (reactor : Sender)
  | reactionCount (c : Int) (m : Nat)
  | memberChange (performer subject : Int)
  deriving DecidableEq, Repr

structure Observation where
  messageKey : Option MessageKey
  author : Principal
  actor : Principal
  target : Principal
  personalReply : Option (Int × Int)
  deriving DecidableEq, Repr

def replyTarget (m : Message) : Principal :=
  match m.replySender with
  | some s => principal s
  | none => .unknown

-- App policy: a new durable reply may form a user-to-user edge iff
-- both roles have concrete user principals. An edit does not create
-- another send event. It also provides no independent editor identity.
def personalEdge (m : Message) : Option (Int × Int) :=
  match key m.chatId m.messageId, principal m.sender, replyTarget m with
  | some _, .user a, .user b => some (a,b)
  | _, _, _ => none

def observe : Event → Observation
  | .posted m => ⟨key m.chatId m.messageId, principal m.sender,
                   principal m.sender, replyTarget m, personalEdge m⟩
  | .edited m => ⟨key m.chatId m.messageId, principal m.sender,
                   .unknown, replyTarget m, none⟩
  | .reaction c n s => ⟨key c n, .unknown, principal s, .unknown, none⟩
  | .reactionCount c n => ⟨key c n, .unknown, .unknown, .unknown, none⟩
  | .memberChange a b => ⟨none, .unknown, .user a, .user b, none⟩

-- Universal role properties (not mere samples).
theorem chat_dominates (u : Option Int) (c : Int) :
    principal ⟨u, some c⟩ = .chat c := rfl

theorem concrete_user (u : Int) :
    principal ⟨some u, none⟩ = .user u := rfl

theorem absent_sender : principal ⟨none, none⟩ = .unknown := rfl

theorem posted_author_independent_of_reply (m : Message) (r : Option Sender) :
    (observe (.posted {m with replySender := r})).author =
    (observe (.posted m)).author := rfl

theorem edited_author_and_key_preserved (m : Message) :
    ((observe (.edited m)).author, (observe (.edited m)).messageKey) =
    ((observe (.posted m)).author, (observe (.posted m)).messageKey) := rfl

theorem edits_create_no_reply_edge (m : Message) :
    (observe (.edited m)).personalReply = none := rfl

theorem editor_not_exposed (m : Message) :
    (observe (.edited m)).actor = .unknown := rfl

theorem zero_message_no_key (c : Int) : key c 0 = none := rfl

theorem zero_message_no_edge (m : Message) :
    personalEdge {m with messageId := 0} = none := rfl

theorem sender_chat_no_personal_edge
    (c chat : Int) (n : Nat) (u : Option Int) (r : Option Sender) :
    personalEdge ⟨c,n,⟨u,some chat⟩,r⟩ = none := by
  unfold personalEdge
  cases h : key c n <;> rfl

theorem reply_chat_no_personal_edge
    (c chat : Int) (n : Nat) (s : Sender) (u : Option Int) :
    personalEdge ⟨c,n,s,some ⟨u,some chat⟩⟩ = none := by
  unfold personalEdge
  cases h : key c n <;> cases hp : principal s <;> rfl

theorem concrete_users_can_reply (c a b : Int) (n : Nat) :
    personalEdge ⟨c,n+1,⟨some a,none⟩,some ⟨some b,none⟩⟩ =
      some (a,b) := by
  simp [personalEdge,key,principal,replyTarget]

theorem reaction_actor_not_message_author (c : Int) (n : Nat) (s : Sender) :
    (observe (.reaction c n s)).author = .unknown := rfl

theorem reaction_count_no_actor (c : Int) (n : Nat) :
    (observe (.reactionCount c n)).actor = .unknown := rfl

theorem member_roles (a b : Int) :
    ((observe (.memberChange a b)).actor,
     (observe (.memberChange a b)).target) = (.user a,.user b) := rfl

-- Witness: same local message number under different chat IDs partitions keys.
example : key (-1000000000123) 17 ≠ key (-1000000000456) 17 := by decide
example : Principal.user 41 ≠ Principal.chat 41 := by decide
example : personalEdge ⟨-1000000000123,17,⟨some 41,none⟩,
                          some ⟨some 42,none⟩⟩ = some (41,42) := by decide
example : personalEdge ⟨-1000000000123,17,⟨some 41,none⟩,
                          some ⟨some 42,some (-1000000000123)⟩⟩ = none := by decide

end TelegramCleanroom
