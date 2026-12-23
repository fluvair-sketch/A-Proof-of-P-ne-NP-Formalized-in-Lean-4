import QuantTickets

/-! The ordered mandatory pair on the native two-slot interface. -/
namespace CoastlineQ.Own.Slice
open KnotRoundTrip.Next.Coast.Native (Meta Addr)

def heads {Q : Type} (m : Meta Q) : Addr :=
  Quant.Tickets.two (.work m.workHead) (.out m.outHead)

end CoastlineQ.Own.Slice
