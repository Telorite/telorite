import AsyncProtocols

-- This bounded manifest is an independent executable test-input generator.
-- Bounds are deliberately small and asymmetric; the safety proof itself
-- is not limited to them.
namespace TraceManifest
def boolText (b : Bool) : String := if b then "1" else "0"
def join (xs : List String) : String := String.intercalate "\t" xs
def idText (ids : List Nat) : String := String.intercalate "," (ids.map toString)

def pollRows : List String :=
  [[10,14,29,60,101], [1,1024,5000]].flatMap fun ids =>
    (List.range ids.length).flatMap fun i =>
      let admitted := i+1
      let last := (ids[i]?.getD 0)+1
      let endings := if admitted < ids.length then ["stop","resume","reject","pending_stop","pending_drop"] else ["stop"]
      endings.map fun ending =>
        let acks := if ending == "stop" then [last]
          else if ending == "resume" then [last, (ids.getLast?.getD 0)+1]
          else []
        join ["polling", idText ids, toString admitted, ending, if acks.isEmpty then "-" else idText acks]

def webhookRows : List String :=
  [0,2].flatMap fun queued => [false,true].flatMap fun reject =>
    [false,true].flatMap fun cancelWait => [false,true].map fun late =>
      join ["webhook",toString queued,boolText reject,boolText cancelWait,boolText late,
        if reject then "1" else "0","2"]

def leaseAckRows : List String :=
  [2,3,7,30,73].flatMap fun ttl =>
    ([0,1,ttl-1,ttl,ttl+1,ttl*2].eraseDups).map fun lag =>
      join ["lease_ack",toString ttl,toString lag,boolText (decide (lag < ttl))]

def leaseHeartbeatRows : List String :=
  [0,1,5,9,10,11,19,20,21,22,25,28,29].map fun lag =>
    join ["lease_heartbeat","30",toString lag,"1"]

def drafterRows : List String :=
  [false,true].flatMap fun lost =>
    [["A"],["C"],["A","C","A"],["C","A","B"]].flatMap fun desired =>
      [false,true].flatMap fun rich => [false,true].map fun outbound =>
        join ["drafter",boolText lost,String.intercalate "," desired,boolText rich,
          boolText outbound,desired.getLast?.getD ""]

#guard pollRows.length == 32
#guard webhookRows.length == 16
#guard leaseAckRows.length == 29
#guard leaseHeartbeatRows.length == 13
#guard drafterRows.length == 32

-- Semantic link for the deadline table: no ACK at or after deadline
-- can satisfy the strict freshness predicate of the independent protocol.
theorem lateRowsNotFresh (ttl lag : Nat) (late : ttl ≤ lag) :
    decide (lag < ttl) = false := by simp [Nat.not_lt.mpr late]
#print axioms lateRowsNotFresh
end TraceManifest

def main : IO Unit := do
  for row in TraceManifest.pollRows ++ TraceManifest.webhookRows ++
      TraceManifest.leaseAckRows ++ TraceManifest.leaseHeartbeatRows ++
      TraceManifest.drafterRows do
    IO.println row
