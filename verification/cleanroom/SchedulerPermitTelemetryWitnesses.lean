import SchedulerPermitTelemetryContract
open Supplement
open Supplement.Phase

/-- Literal pre/post/outcome and ledger expectations, selected independently from
the documentation. Each neighboring state is an explicit observable cut. -/
def check (s : State) (t : Ticket) (act : Action) (expected : State)
    (reply : Reply) (gd sd : Nat) : Bool :=
    single s t act == (expected,reply) &&
    globalDebit expected == gd && scopedDebit expected == sd &&
    valid expected

-- ingress saturation, actor backlog saturation, superseding at capacity
#guard check ⟨true,absent,absent⟩ .a .offer ⟨true,ingress,absent⟩ .applied 0 0
#guard check ⟨true,ingress,absent⟩ .b .offer ⟨true,ingress,absent⟩ .queueFull 0 0
#guard check ⟨true,ingress,absent⟩ .a .accept ⟨true,pending,absent⟩ .applied 0 0
#guard check ⟨true,pending,absent⟩ .b .offer ⟨true,pending,ingress⟩ .applied 0 0
#guard check ⟨true,pending,ingress⟩ .b .accept ⟨true,pending,refusedBacklog⟩ .queueFull 0 0
#guard replace ⟨true,pending,ingress⟩ .b == (⟨true,superseded,pending⟩,.applied)
#guard check ⟨true,superseded,pending⟩ .a .grant ⟨true,superseded,pending⟩ .ignored 0 0
-- pregrant cancellation and stale events
#guard check ⟨true,pending,absent⟩ .a .cancel ⟨true,withdrawn,absent⟩ .applied 0 0
#guard check ⟨true,ingress,absent⟩ .a .cancel ⟨true,withdrawn,absent⟩ .applied 0 0
#guard check ⟨true,withdrawn,absent⟩ .a .accept ⟨true,withdrawn,absent⟩ .ignored 0 0
-- debit at grant, start does not double-debit, only explicit noRequest refunds
#guard check ⟨true,pending,absent⟩ .a .grant ⟨true,reserved,absent⟩ .applied 1 1
#guard check ⟨true,reserved,absent⟩ .a .start ⟨true,started,absent⟩ .applied 1 1
#guard check ⟨true,started,absent⟩ .a .start ⟨true,started,absent⟩ .ignored 1 1
#guard check ⟨true,reserved,absent⟩ .a .noReq ⟨true,noRequest,absent⟩ .applied 0 0
#guard check ⟨true,noRequest,absent⟩ .a .noReq ⟨true,noRequest,absent⟩ .ignored 0 0
#guard check ⟨true,reserved,absent⟩ .a .cancel ⟨true,uncertain,absent⟩ .applied 1 1
#guard check ⟨true,started,absent⟩ .a .cancel ⟨true,uncertain,absent⟩ .applied 1 1
#guard check ⟨true,started,absent⟩ .a .noReq ⟨true,started,absent⟩ .ignored 1 1
#guard check ⟨true,started,absent⟩ .a .finish ⟨true,completed,absent⟩ .applied 1 1
#guard check ⟨true,completed,absent⟩ .a .finish ⟨true,completed,absent⟩ .ignored 1 1
-- other scope blocks despite apparent global availability; refund restores capacity
#guard check ⟨true,reserved,pending⟩ .b .grant ⟨true,reserved,pending⟩ .blocked 1 1
#guard check ⟨true,completed,pending⟩ .b .grant ⟨true,completed,pending⟩ .blocked 1 1
#guard check ⟨true,reserved,pending⟩ .a .noReq ⟨true,noRequest,pending⟩ .applied 0 0
#guard check ⟨true,noRequest,pending⟩ .b .grant ⟨true,noRequest,reserved⟩ .applied 1 2
-- pending/ingress closure and still-valid granted permits
#guard shutdown ⟨true,ingress,pending⟩ == ⟨false,closed,closed⟩
#guard shutdown ⟨true,reserved,pending⟩ == ⟨false,reserved,closed⟩
#guard shutdown ⟨true,started,pending⟩ == ⟨false,started,closed⟩
#guard shutdown ⟨true,completed,withdrawn⟩ == ⟨false,completed,withdrawn⟩
#guard check ⟨false,closed,absent⟩ .b .offer ⟨false,closed,absent⟩ .closed 0 0
#guard check ⟨false,reserved,closed⟩ .b .grant ⟨false,reserved,closed⟩ .closed 1 1
#guard check ⟨false,reserved,closed⟩ .a .start ⟨false,started,closed⟩ .applied 1 1
#guard check ⟨false,started,closed⟩ .a .cancel ⟨false,uncertain,closed⟩ .applied 1 1
#guard check ⟨false,started,closed⟩ .a .finish ⟨false,completed,closed⟩ .applied 1 1
#guard check ⟨false,reserved,closed⟩ .a .noReq ⟨false,noRequest,closed⟩ .applied 0 0
-- S09 diagnostic observer, actual attempted transition and unchanged correlation
def n : Notice := ⟨.a,some 77,.enqueued⟩
def m : Notice := ⟨.a,some 77,.granted⟩
#guard attemptedNotice ⟨true,ingress,absent⟩ .a .accept (some 77) == some n
#guard attemptedNotice ⟨true,pending,absent⟩ .a .grant (some 77) == some m
#guard attemptedNotice ⟨true,reserved,pending⟩ .b .grant (some 88) == none
#guard attemptedNotice ⟨true,pending,ingress⟩ .b .accept (some 88) == none
#guard attemptedNotice ⟨true,reserved,absent⟩ .a .cancel (some 77) == some ⟨.a,some 77,.completed .cancelledAfterGrant⟩
#guard attemptedNotice ⟨true,started,absent⟩ .a .finish none == some ⟨.a,none,.completed .success⟩
#guard attemptedNotice ⟨true,reserved,absent⟩ .a .noReq (some 77) == some ⟨.a,some 77,.completed .noRequest⟩
#guard attemptedNotice ⟨true,completed,absent⟩ .a .finish (some 77) == none
#guard handoff [] 1 n == ([n],true)
#guard handoff [n] 1 m == ([n],false)
#guard handoff [n] 2 m == ([n,m],true)
#guard handoff [] 0 n == ([],false)
#guard consumeNotice ⟨true,reserved,pending⟩ false == ⟨true,reserved,pending⟩
