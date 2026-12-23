import VAdvice
import VTwin
import ITop

/-! A direct common-price implication BEFORE quantifying over all
levels. Select one admission reduction and one finite resolution for
a given public gate. Each actual opposed pair surviving that resolution
forces refusals on both corresponding positive tickets. -/
namespace KnotRoundTrip.Next.Batch
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn FixedTests
open Ports (Bits)
open Thread (Public Built)
open Register (Gate)
open Plain (sound)
open scoped Classical
noncomputable section
attribute [local irreducible] Floor.print

structure Conversion where
  f : Bits → Bits
  fast : f∈FP
  right : ∀ w, w∈task ↔ f w∈SAT.language

theorem exists_conversion : Nonempty Conversion := by
  obtain ⟨f,p,h⟩ := SAT.NPHard_language task task_NP
  exact ⟨f,p,h⟩

variable {g y : Bits → Bits} {D : Gate} {k : ℕ} {z t : Bits}

def test (c : Conversion) (i : Bool) (z : Bits) := Guard.word (c.f (token z i))
def printed (c : Conversion) (i : Bool) (z : Bits) := Floor.print (test c i z)
def admission (c : Conversion) (D : Gate) (i : Bool) : Language :=
  {z | Floor.refused D (test c i z)}

theorem test_fp (c : Conversion) (i : Bool) : test c i∈FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP [true,i])) c.fast) Guard.word_fp
theorem public_target (c : Conversion) (i : Bool) : printed c i∈FP :=
  mem_FP_comp (test_fp c i) Floor.poly

theorem blanket (c : Conversion) (i : Bool) (z : Bits) :
    ThreeSAT.Witness (test c i z) [] := Guard.empty _

theorem switch (p : Prints task g) (c : Conversion) (z : Bits) (i : Bool) :
    Switch.collision (Floor.pair (test c i z)) ↔ yes (child (query g z) i) :=
  (Floor.original _).trans ((c.right _).symm.trans (kids p z i).symm)

theorem cheap (c : Conversion) (f : Public D) (i : Bool) : admission c D i∈P := by
  have q := public_target c i
  have t := f.comp (mem_FP_pair q (mem_FP_comp q Guard.start_fp))
  apply FPPred.mem_P
  exact t.of_iff (fun z => by
    simp only [admission,Floor.refused,printed,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,
      Function.comp_apply])

theorem horizon (p : Prints task g) (c : Conversion) (fp : Public D) :
    ∃ m, ∀ z t, view m (query g z)=view m (query g t) → ∀ i,
      Floor.refused D (test c i z) ↔ Floor.refused D (test c i t) := by
  have seen (i : Bool) := (recover_output p _).mp (cheap c fp i)
  choose level r read using seen
  refine ⟨Finset.univ.sup level,fun z t e i => ?_⟩
  have le := Finset.le_sup (f:=level) (Finset.mem_univ i)
  have a := read i z
  rw [LivePairs.lower le e] at a
  exact a.symm.trans (read i t)

theorem two_bills (p : Prints task g) (c : Conversion) (b : ∀ x, Built x (y x))
    (s : ∀ x, sound x (y x) (D x)) (o : Opposite g k z t)
    (common : ∀ i, Floor.refused D (test c i z) ↔ Floor.refused D (test c i t)) :
    (∀ i, Floor.refused D (test c i z) ∧ Floor.refused D (test c i t)) ∧
    Floor.Witnessed y D (test c false z) ∧ Floor.Witnessed y D (test c true t) := by
  have bits (i : Bool) : Floor.refused D (test c i z) ∧ Floor.refused D (test c i t) := by
    cases i
    · have no : ¬yes (child (query g t) false) := mt (o.right.2 false).mp (by decide)
      have r := Floor.required b s (blanket c false t) (mt (switch p c t false).mp no)
      exact ⟨(common false).mpr r,r⟩
    have no : ¬yes (child (query g z) true) := mt (o.left.2 true).mp (by decide)
    have r := Floor.required b s (blanket c true z) (mt (switch p c z true).mp no)
    exact ⟨r,(common true).mp r⟩
  exact ⟨bits,
    (Floor.priced b s (blanket _ _ _)).mpr
      ⟨(switch p _ _ _).mpr ((o.left.2 false).mpr rfl),(bits _).1⟩,
    (Floor.priced b s (blanket _ _ _)).mpr
      ⟨(switch p _ _ _).mpr ((o.right.2 true).mpr rfl),(bits _).2⟩⟩

theorem before_limit (p : Prints task g) (c : Conversion) (b : ∀ x, Built x (y x))
    (f : Public D) (s : ∀ x, sound x (y x) (D x)) :
    ∃ m, ∀ z t, Opposite g m z t →
    (∀ i, Floor.refused D (test c i z) ∧ Floor.refused D (test c i t)) ∧
    Floor.Witnessed y D (test c false z) ∧ Floor.Witnessed y D (test c true t) := by
  obtain ⟨m,h⟩ := horizon p c f
  exact ⟨m,fun z t o => two_bills p c b s o (h z t (congrArg Prod.fst (o.visible none)))⟩

def demand (c : Conversion) (y : Bits → Bits) :=
  ∀ D : Gate, Public D → (∀ x, sound x (y x) (D x)) →
    ∃ z t, Floor.Witnessed y D (test c false z) ∧ Floor.Witnessed y D (test c true t)

theorem price_iff (c : Conversion) (fp : y∈FP) (b : ∀ x, Built x (y x)) :
    demand c y ↔ P≠NP := by
  constructor
  · intro force eq
    obtain ⟨D,f,s,u⟩ := JointLink.same_gate fp b eq
    obtain ⟨z,_,l,_⟩ := force D f s
    have h := (u (printed c false z)).2.1 JointLink.Y
    exact (by decide : ¬(16:ℤ)≤0) (l.joint.trans_eq h)
  intro ne D f s
  obtain ⟨g,p⟩ := fix_once
  obtain ⟨m,h⟩ := before_limit p c b f s
  obtain ⟨z,t,o⟩ := (target p).mp (Positive.Lap.r1_strength.mpr ne) m
  exact ⟨z,t,(h z t o).2⟩
end
end KnotRoundTrip.Next.Batch
