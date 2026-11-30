import MCHammer.ModelCheck

/-!
# The alternating bit protocol: fairness premises

A sender repeats a message with its bit until an acknowledgement with that bit comes back; the
receiver takes a message whose bit it expects and acknowledges the bit of the last message it
took. Both channels lose what they carry when the inputs say so. Every message is acknowledged if
both channels deliver infinitely often, but not if only the message channel does. A lone LTL
specification `G F p ∧ … → φ` is checked as `φ` with each `p` a fairness condition; a lasso that
refutes it is checked against the specification itself.
-/

open MCHammer Smv

namespace MCHammer.Examples.Channel

def abp : Program := smv {
  MODULE main
  IVAR
    lose_msg : boolean;  -- the message channel loses the message of this step
    lose_ack : boolean;  -- the acknowledgement channel loses the acknowledgement of this step
  VAR
    busy : boolean;      -- the sender has a message that is not acknowledged yet
    sbit : boolean;      -- the bit the sender sends with it
    rbit : boolean;      -- the bit the receiver expects next; it acknowledges !rbit
  DEFINE
    taken := busy & !lose_msg & sbit = rbit;
    acked := busy & !lose_ack & !rbit = sbit;
  ASSIGN
    init(busy) := FALSE;
    next(busy) := case !busy : {FALSE, TRUE}; acked : FALSE; TRUE : busy; esac;
    init(sbit) := FALSE;
    next(sbit) := acked ? !sbit : sbit;
    init(rbit) := FALSE;
    next(rbit) := taken ? !rbit : rbit;
  INVARSPEC NAME in_step := !busy -> sbit = rbit
  LTLSPEC NAME acknowledged := G F !lose_msg & G F !lose_ack -> G (busy -> F !busy)
  LTLSPEC NAME acks_lost := G F !lose_msg -> G (busy -> F !busy)
}

theorem in_step : abp.Satisfies (abp.spec "in_step") := by
  mc_hammer

theorem acknowledged : abp.Satisfies (abp.spec "acknowledged") := by
  mc_hammer

theorem acks_lost : abp.Violates (abp.spec "acks_lost") := by
  mc_hammer

end MCHammer.Examples.Channel

#print axioms MCHammer.Examples.Channel.in_step
#print axioms MCHammer.Examples.Channel.acknowledged
#print axioms MCHammer.Examples.Channel.acks_lost
