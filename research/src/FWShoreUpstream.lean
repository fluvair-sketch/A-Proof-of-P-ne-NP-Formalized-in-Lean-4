import OwnCubePressExit

/-! Start with the original supply, keep the actual last selected code
and reduce its failure on that same page.  The bill uses the one-row
opening precisely at the selected origin, with no extra guard hypothesis. -/
namespace FinalWeave.Upstream
open Complexity Complexity.TM
open KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own.Cube.OriginCut
open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open Pairs (Input)
open _root_.Weave.OddCube (Corner)
open scoped Classical
noncomputable section

set_option maxHeartbeats 2500000 in
theorem actual (s : Supply) (N : ℕ) :
    ∃ (j : ℕ) (A : TM j) (l u n : ℕ) (R : Bits → Bits) (c : Bits),
      let p := Shore.page A l
      Shore.real A l ∧ N≤u ∧ 0<u ∧ R∈FP ∧ Press.SourceTest R ∧ c.length≤p.length^3 ∧
      ∃ (P : Pairs p n) (f : Slot (3*u) → Input n) (a : Corner ↪ Slot (3*u))
        (w : PNP.ArithmeticTransfer.Joint s u),
        Function.Injective f ∧ Press.twist P (R (pair p c)) f a ∧
        w.run = Press.replay s P (R (pair p c)) f {a _root_.Weave.OddCube.origin} false ∧
        ∀ q, w.precise q ∧ w.charge q=q*2^(3*u) := by
  obtain ⟨R,fp,source,_,_,_,_,_,_,m,_,_,_,_,_,_,_,_,_,_,stages⟩ := Press.price_point s
  obtain ⟨u,high,large,_,_,_,x,_,_,_,_,r,e,_,_,_,P,f,_,_,_,group,_,paid,_⟩ := stages N
  let c := (r.code r.last).encode
  let p := Shore.page m.A x.val
  let z := R (pair p c)
  have pos : 0 < u := by omega
  have inj : Function.Injective f := group.1.matching.distinct
  have sat : z∈SAT.language := paid.2.2.1
  let S := ({e _root_.Weave.OddCube.origin} : Finset (Slot (3*u)))
  have price := Press.section_price s P z false f S pos inj sat
  obtain ⟨_,w,_,run,_,_,_,_,_,info⟩ := price
  exact ⟨_,m.A,x.val,u,_,R,c,x.property,high,pos,fp,source,paid.2.1.1,P,f,e,w,
    inj,paid.2.2.2.2.1,run,fun q => ⟨(info q).2.1,(info q).2.2.2.2.1⟩⟩

end
end FinalWeave.Upstream
#print axioms FinalWeave.Upstream.actual
