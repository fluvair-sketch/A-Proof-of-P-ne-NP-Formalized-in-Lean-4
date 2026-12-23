import OwnCompile

/-! A block is witnessed on the actual decoded KEEP row, using
the ordered old reads of one fixed circuit. -/
namespace CoastlineQ.Own.Cube.Block
open Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits decodeTrialBits)

def Stops (P : Quant.Packet) (D : RawCircuit) (r : Bits) :=
  ∃ t m a v, decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v) ∧
    NativeJoin.prior (inv P D) t m a v = false

end CoastlineQ.Own.Cube.Block
