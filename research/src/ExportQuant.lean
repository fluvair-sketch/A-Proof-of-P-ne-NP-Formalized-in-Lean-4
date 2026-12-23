import Lean
import QuantJoinPair
import QuantTight

/-! The certificates are outputs of Lean definitions. No theorem
reads them and the examples can be regenerated from source. -/
open Lean Elab Command CoastlineQ.Quant
run_cmd do
  let W := KnotRoundTrip.Next.Coast.Native.width 83
  let single := fun i => (Print.stageFormula 83 (PairDemo.G i) .tru).compileRaw W
  let root := System.FilePath.mk "Elevator" / "examples" / "quant"
  let files : List (String × List Bool) :=
    [("joined.bits",PairDemo.code.encode),("pointer.bits",(single false).encode),
     ("state.bits",(single true).encode),("pointer.row",PairDemo.record 1 2),
     ("state.row",PairDemo.record 3 3),("empty.row",PairDemo.record 1 3),
     ("init.row",Tight.initRow),("keep.row",CoastlineQ.Neighbor.record 2),("ban.row",Tight.banRow)]
  for (name,x) in files do
    let data := String.ofList (x.map fun b => if b then '1' else '0')
    let path := root / name
    if ← path.pathExists then
      unless (← IO.FS.readFile path)=data do throwError "Existing file differs {name}"
    else IO.FS.writeFile path data
    logInfo m!"PASS {name}, {x.length} bits"
  logInfo m!"Compiled conjunction has {PairDemo.code.length} gates."
