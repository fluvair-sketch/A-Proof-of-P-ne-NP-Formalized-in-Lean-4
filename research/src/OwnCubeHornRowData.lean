import OwnMenuRow

/-! One native KEEP at the raw checkpoint. Each of its three
observations evaluates a reader on a single specified local fact. -/
namespace CoastlineQ.Own.Cube.HornRow
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant
open Menu.Row (heads values old)
noncomputable section

abbrev Reader (P : Packet) := BoolInv 2 P.D.toTM.Q

structure Gate (P : Packet) where
  word : Bits
  m : Meta P.D.toTM.Q
  x : Γ
  y : Γ
  start : m = viewMeta P.cfg
  work : x = (P.cfg.work 0).read
  out : y = P.cfg.output.read
  len : word.length = trialBitLength 2 P.w
  dec : decodeTrialBits (k:=2) P.w P.state word = some (.closure 0 m (heads m true) (old x y true))
  active : Staged.active P 0 m (heads m true) (old x y true)

namespace Gate
variable {P : Packet} (g : Gate P)

def eval1 (H : Reader P) := H 0 g.m (heads g.m false) (values g.x g.y false)
def eval2 (H : Reader P) := H 0 g.m (heads g.m true) (values g.x g.y true)
def next (H : Reader P) :=
  H 1 (Staged.after P g.m (old g.x g.y true)) (heads g.m true)
    (Staged.contents P g.m (heads g.m true) (old g.x g.y true))

def key1 := query P.D P.w 0 g.m (heads g.m false) (values g.x g.y false)
def key2 := query P.D P.w 0 g.m (heads g.m true) (values g.x g.y true)
def key3 := query P.D P.w 1 (Staged.after P g.m (old g.x g.y true)) (heads g.m true)
  (Staged.contents P g.m (heads g.m true) (old g.x g.y true))

theorem sizes : g.key1.length = width P.w ∧ g.key2.length = width P.w ∧
    g.key3.length = width P.w :=
  ⟨fixed _ _ _,fixed _ _ _,fixed _ _ _⟩

theorem prior (H : Reader P) :
    NativeJoin.prior H 0 g.m (heads g.m true) (old g.x g.y true) = true ↔
      g.eval1 H = true ∧ g.eval2 H = true := by
  rw [Menu.Row.ordered_pairs]
  exact ⟨fun h => ⟨h false,h true⟩,fun h d => by cases d; exact h.1; exact h.2⟩

theorem iff_pass (H : Reader P) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state H g.word = true ↔
      (g.eval1 H = true ∧ g.eval2 H = true → g.next H = true) := by
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ g.dec,Stop.transition,imp_iff_right g.active,g.prior H]
  rfl

end Gate
end
end CoastlineQ.Own.Cube.HornRow
#print axioms CoastlineQ.Own.Cube.HornRow.Gate.prior
#print axioms CoastlineQ.Own.Cube.HornRow.Gate.iff_pass
