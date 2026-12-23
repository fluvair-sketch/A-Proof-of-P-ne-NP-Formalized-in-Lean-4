import FWLastEnd

/-! Exact cardinal cost of recovering the current failure inside the
    fixed terminal list. Tags are arbitrary, and the existence direction
    does not give an efficient procedure for producing them. -/
namespace FinalWeave.LastStep
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube (forcedSet)
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (failure)
open PNP.Weaving (Supply)
open PNP.Replay (Slot)
open Pairs (Input)
open _root_.Weave.OddCube (Corner)
open scoped Classical
noncomputable section
variable {p : Bits} {F H R : Bits → Bits} {n t u b : ℕ} {T : Finset Bits}
    {e : Corner ↪ Slot (3*u)}

theorem exact_tags (a : Trail.Final F H p (t+1) T) (s : Supply)
    (P : Pairs p n) (f : Slot (3*u) → Input n) (src : Press.SourceTest R)
    (valid : p∈Shore.dom) (inj : Function.Injective f) (pos : 0<u) :
    locator s P f e F H R T t b ↔ t+1≤2^b := by
  constructor
  · rintro ⟨tag,read,law⟩
    obtain ⟨w,_,all⟩ := all_codes a s P f e src valid inj pos
    have identifies (k : Fin (t+1)) : read w.run (tag k)=failure F H p k.val := by
      have item := (a.rows k.val k.isLt).2.1
      rw [(all _ item.2.1).2]
      exact (item.2.2 _ (law k).1).mp (law k).2
    have unique : Function.Injective tag := by
      intro x y same
      apply a.different
      exact (identifies x).symm.trans ((congrArg (read w.run) same).trans (identifies y))
    simpa [Input] using Fintype.card_le_of_injective tag unique
  intro le
  have card : Fintype.card (Fin (t+1)) ≤ Fintype.card (Input b) := by
    simpa [Input] using le
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le card
  let line : Fin (t+1) → Bits := fun k => failure F H p k.val
  refine ⟨tag,fun _ => Function.extend tag line (fun _ => []),fun k => ?_⟩
  dsimp only
  rw [tag.injective.extend_apply]
  exact ⟨(a.rows _ k.isLt).2.1.1,(a.diagonal k.isLt k.isLt).mpr rfl⟩

/- C is chosen once before the lower bound L on the scale. It cannot
    be used to hide an extra factor growing like the matrix dimension. -/
set_option maxHeartbeats 2400000 in
theorem quadratic (s : Supply) :
    ∃ C : ℕ, 0<C ∧ ∀ L : ℕ,
      ∃ (p : Bits) (t u n : ℕ) (F H R : Bits → Bits) (T : Finset Bits)
        (P : Pairs p n) (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u)),
        L≤u ∧ 0<u ∧ Trail.Final F H p (t+1) T ∧
        (2^(3*u))^2 ≤ p.length^6 ∧ p.length^6 < C*(t+1) ∧
        ∀ b, (locator s P f e F H R T t b ↔ t+1≤2^b) ∧
          (locator s P f e F H R T t b → (2^(3*u))^2<C*2^b) := by
  obtain ⟨R,_,src,_,_,_,_,_,_,m,q,_,_,C,_,_,_,_,pos,_,stages⟩ := Press.price_point s
  refine ⟨C,pos,fun L => ?_⟩
  obtain ⟨u,hi,large,_,_,_,x,B,y,h,T,r,e,d,align,integr,P,f,_,_,_,group,_⟩ := stages L
  let p := Shore.page m.A x.val
  have valid : p∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own m.A x.val
  have size : p.length=m.J*2^u := by
    rw [←align.stage.data.size,align.stage.packet]
  have power : (2^(3*u))^2 ≤ p.length^6 := by
    have base : 2^u ≤ p.length := by rw [size];exact Nat.le_mul_of_pos_left _ m.pos
    rw [←pow_mul,show 3*u*2=u*6 by omega,pow_mul]
    exact Nat.pow_le_pow_left base 6
  have strict := align.stage.entries.2
  rw [align.stage.packet] at strict
  have upper : p.length^6 < C*h :=
    integr.2.2.2.2.2.2.1.trans_lt (Nat.mul_lt_mul_of_pos_left strict pos)
  have time : h-1+1=h := Nat.sub_add_cancel (by omega : 1≤h)
  have run : Trail.Final q.writer.fn q.reader.fn p (h-1+1) T := by
    rw [time]
    exact align.stage.trail.final
  have cap : p.length^6 < C*(h-1+1) := by rw [time];exact upper
  refine ⟨p,h-1,u,_,q.writer.fn,q.reader.fn,R,T,P,f,e,hi,by omega,run,power,cap,fun b => ?_⟩
  have rule := exact_tags (e:=e) (b:=b) run s P f src valid
    group.1.matching.distinct (by omega)
  exact ⟨rule,fun locate => (power.trans_lt cap).trans_le
    (Nat.mul_le_mul_left _ (rule.mp locate))⟩

end
end FinalWeave.LastStep
#print axioms FinalWeave.LastStep.exact_tags
#print axioms FinalWeave.LastStep.quadratic
