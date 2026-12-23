import KnotOrbit
import KnotColour
import VLResidueRank
import VLAlignedEndpoint

/-! Compare the projective tests on one table. The Aligned amplifier
has a separate dimension and is used only for the stated predicate. -/
namespace KnotRoundTrip.Synthesis
open VerifierLift VerifierLift.Known
open VerifierLift.Residue
open KnotRoundTrip.Pivots
open Source (Word)
open PNP Replay Complexity BarrierRoundTrip
open scoped Classical
noncomputable section
variable {f : Word → Word} {y : Word} {q b t : ℕ}

def feasible (f : Word → Word) (y : Word) (q : ℕ) (test : Book (Loop.power y) → Prop) :=
  {p | ∃ u : Book (Loop.power y), u.run=Cost.history f y ∧ Accurate u q ∧ test u ∧ u.total q=p}

theorem exact (ok : correct f) (hq : Loop.power y+1 ≤ q) (b : ℕ) :
    let cost := q*(2^(Loop.power y)+((Link.pairing (restricted f y)).rank/2-b))
    IsLeast (feasible f y q (fun u => rawRank u≤b)) cost ∧
    IsLeast (feasible f y q (fun u => Adjusted u q b)) cost ∧
    IsLeast (feasible f y q (fun u => Retains u q b)) cost := by
  have e : (Link.pairing (restricted f y)).rank/2=(missed f y).card := by
    rw [(linking ok y).1];omega
  rw [e]
  obtain ⟨u,s,l,r,g,c,fees⟩ := Cost.sharp ok y b
  have lim : rawRank u ≤ b := by
    rw [rawRank,firstError,secondError,l,r,add_zero,add_zero,g]
    exact (rank_cap _).trans c
  obtain ⟨a,ret,_,_,value⟩ := fees q
  have pass (v : Book (Loop.power y)) (h : v.run=Cost.history f y)
      (cap : Adjusted v q b) : Retains v q b := by
    apply together _ _ cap
    rw [h,(Cost.slices _ _).2.2]
    exact clear_pack _ (thin f y)
  refine ⟨⟨⟨u,s,a,lim,value⟩,?_⟩,⟨⟨u,s,a,adjust _ q lim,value⟩,?_⟩,⟨⟨u,s,a,ret,value⟩,?_⟩⟩
  · rintro _ ⟨v,h,hv,l',rfl⟩
    exact Cost.floor ok v h hq hv (pass v h (adjust _ q l'))
  · rintro _ ⟨v,h,hv,adj,rfl⟩
    exact Cost.floor ok v h hq hv (pass v h adj)
  · rintro _ ⟨v,h,hv,ret',rfl⟩
    exact Cost.floor ok v h hq hv ret'

/-- Arbitrarily many link pivots coexist with the optimum total and
a zero second bill. The subtracted error is not being set to zero. -/
theorem compensate (ok : correct f) (y : Word) :
    ∃ u : Book (Loop.power y), u.run=Cost.history f y ∧
      u.first.G= -u.second.G ∧ u.first.L=0 ∧ u.second.L=0 ∧
      ∀ q, Accurate u q ∧ u.first.price q=q*2^(Loop.power y) ∧
        u.second.price q=0 ∧ u.total q=q*2^(Loop.power y) ∧
        (Loop.power y+1 ≤ q →
          (Link.pairing (restricted f y)).rank=2*rawRank u ∧
          Nat.card (shared q u)=2^(q*(2^(Loop.power y)-rawRank u))) := by
  obtain ⟨u,s,l,r,g,c,fees⟩ := Cost.sharp ok y (missed f y).card
  have ub : rawRank u ≤ (missed f y).card := by
    rw [rawRank,firstError,secondError,l,r,add_zero,add_zero,g]
    exact (rank_cap _).trans c
  refine ⟨u,s,g,l,r,fun q => ?_⟩
  obtain ⟨a,ret,lt,rt,full⟩ := fees q
  rw [Nat.sub_self,mul_zero] at rt
  rw [Nat.sub_self,add_zero] at full
  refine ⟨a,lt,rt,full,fun hq => ?_⟩
  have rr := (exact ok hq (rawRank u)).1.2 ⟨u,s,a,le_rfl,full⟩
  have le := Nat.le_of_mul_le_mul_left rr (show 0<q by omega)
  rw [(linking ok y).1] at le
  have eq : rawRank u=(missed f y).card := by omega
  have cap := thin_peak (Cost.history f y) (Cost.ports y) (restricted f y)
    (Cost.slices f y).2.2 (thin f y) (mask_dual f y) hq
  change Residue.both _ _ (debt f y) at cap
  rw [price ok] at cap
  rw [eq,(linking ok y).1]
  exact ⟨rfl,le_antisymm (cap.2 ⟨u,s,a,full,rfl⟩) ret⟩

theorem amplified (ht : 2≤t) (ok : correct f) (y : Word) :
    (Aligned.TightLoss t (Fault.predicate f y) ↔ Obstruction.word (restricted f y)≠[]) ∧
    (Aligned.TightLoss t (Fault.predicate f y) ↔ ¬Shear.YB (restricted f y)) := by
  rw [Aligned.loss_iff ht,Fault.nonzero,ne_eq,ne_eq,(Obstruction.equivalent ok y).1,
    (Link.vanishing ok y).1]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem joint_result :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ Menu.Common) ∧
    (Menu.Common ↔ ¬OrbitTest.UniformCycle) ∧
    (Menu.Common ↔ P≠NP) ∧
    (P=NP ↔ Obstruction.NoLinks) ∧
    (P=NP ↔ Obstruction.Small) ∧
    (∀ t, 2≤t → (Menu.Common ↔ Aligned.Pressure t)) :=
  ⟨Menu.r1,Menu.r1.symm.trans OrbitTest.r1,Menu.together,
    Obstruction.exact_iff.symm,Obstruction.polynomial_iff.symm,
    fun _ h => Menu.r1.symm.trans (Aligned.endpoint h).2.2.2.2⟩

/-- Unconditional control on arbitrarily long encoded formulas, with
one machine fixed before the length and all named addresses. A chosen
full twist per excess slot is *not* the error link of a row reader. -/
theorem control :
    Control.restriction ∈ P ∧ Control.restriction ∈ NP ∧
    Positive.Lap.RunsOn (fun x => x ∈ Control.bright) (Positive.Lap.answerWith Control.cap) ∧
    ∃ u ∈ FP, ∀ n : ℕ, ∃ x : Word, x.length=14*n ∧
      Positive.compiled x (u x) ∧
      (∀ d, Positive.publicIO d=Positive.validPacket) ∧
      B2.links (2*Fiber.difference x (u x) true) 1 ∧
      B2.links (2*Fiber.difference x (u x) false) 0 ∧
      Positive.parity (u x) (Control.cap x) true=true ∧
      (Positive.Lap.ledger (Positive.Lap.answerWith Control.cap) x).second.price
        (Positive.Lap.precision x)=0 := by
  obtain ⟨p,q,r,u,fp,c,all⟩ := Control.program
  refine ⟨p,q,r,u,fp,fun n => ?_⟩
  obtain ⟨h,size⟩ := Control.examples n
  let x := (Control.exampleCNF n).encode
  obtain ⟨_,_,k,_,_,_,free,_⟩ := all x h
  exact ⟨x,size,c x,Positive.fixed_IO,by rw [Fiber.signed (c x)];rfl,
    by rw [Fiber.signed (c x)];rfl,k,free⟩

end
end KnotRoundTrip.Synthesis
