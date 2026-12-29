import Aeneas
import Spec.OutboundScheduler
namespace outbound_scheduler_spec

open Aeneas Aeneas.Std

def shiftedSequence (sequence minimum : U64) : Option U64 :=
  if h : sequence.val - minimum.val < 2 ^ 64 then
    if minimum.val ≤ sequence.val then
      some (U64.ofNatCore (sequence.val - minimum.val) h)
    else none
  else none

def retireLane (pendingEmpty : Bool) (activePermits : Usize) : Bool :=
  Teloxide.OutboundScheduler.laneRetirable pendingEmpty activePermits.val

def retireWindow (remainingDebits : Usize) : Bool :=
  Teloxide.OutboundScheduler.windowRetirable remainingDebits.val

def reuseTicket (delayed samePriority : Bool) : Bool :=
  Teloxide.OutboundScheduler.ticketStable delayed samePriority

def capacityFits (capacity maximum : Usize) : Bool :=
  decide (¬ maximum.val < capacity.val)

def livePromotedWeight (parked inHeap canStart exactIdentity : Bool)
    (weight : U32) : Option U32 :=
  Teloxide.OutboundScheduler.livePromotedWeight parked inHeap canStart exactIdentity weight

def retireReservation (stale queued : Usize) (ownerMissing : Bool) : Bool :=
  Teloxide.OutboundScheduler.reservationRetirable stale.val queued.val ownerMissing

def reservationWeight (promoted parkedHead : Option U32) : Option U32 :=
  Teloxide.OutboundScheduler.reservationWeight promoted parkedHead

def ownsReservation (sameIdentity exactTicket : Bool) : Bool :=
  Teloxide.OutboundScheduler.reservationOwns sameIdentity exactTicket

end outbound_scheduler_spec
