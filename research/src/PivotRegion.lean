import PivotOrder

/-! Ordinary polynomial-time tests of both the open and closed
prefix, on the actual packed input. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {x y z p r c : Bits} {d j k t w u b : ℕ} {D : TMDesc}

variable {A : TM k} {pad : ℕ} {priorOnly : Bool} {q : Polynomial ℕ}

theorem key_order {X : CoastlineQ.Quant.Packet} {F : Verdict.Rule X.D.toTM}
    (g : x.length=Shore.width p) (l : y.length=Shore.width p) :
    rank p X F x<rank p X F y ↔ weight X F x<weight X F y ∨
      (¬weight X F y<weight X F x ∧ Nat.fromBits x<Nat.fromBits y) := by
  constructor
  · intro u
    have v := mono l u.le
    rcases v.eq_or_lt with e|h
    · rw [rank,rank,e] at u
      exact .inr ⟨not_lt.mpr e.le,Nat.add_lt_add_iff_left.mp u⟩
    exact .inl h
  rintro (h|⟨h,u⟩)
  · exact ordered g h
  rcases (le_of_not_gt h).eq_or_lt with e|s
  · rw [rank,rank,e];exact Nat.add_lt_add_left u _
  exact ordered g s

theorem compares (h : real A pad) (l : x.length=Shore.width (page A pad))
    (g : y.length=Shore.width (page A pad)) :
    preceding (widthOf A) (stateOf A) (page A pad) x y ↔ order A pad x<order A pad y := by
  rw [preceding,physical_time h l g,physical_time h g l,nativeBinaryLess_exact,
    and_iff_right (l.trans g.symm)]
  exact (key_order (X:=Verdict.pack A pad) (F:=Verdict.rule A) l g).symm

def part (u b : ℕ) (priorOnly : Bool) (p r x : Bits) :=
  x.length=Shore.width p ∧
    (if priorOnly then preceding u b p x r else ¬preceding u b p r x)
def area (u b : ℕ) (i : Bool) (p r : Bits) :=
  (Cone.allRows p).filter fun x => part u b i p r x
theorem included (u b : ℕ) (i : Bool) (p r x : Bits) :
    x∈area u b i p r ↔ part u b i p r x := by
  rw [area,Finset.mem_filter,Cone.member]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem areas (h : real A pad) (l : r.length=Shore.width (page A pad)) :
    let p := page A pad
    area (widthOf A) (stateOf A) true p r=prior (Cone.allRows p) (order A pad) r ∧
    area (widthOf A) (stateOf A) false p r=through (Cone.allRows p) (order A pad) r := by
  constructor
  · ext x
    rw [included,prior,Finset.mem_filter,Cone.member,part,ite_eq_left rfl]
    exact and_congr_right fun g => compares h g l
  ext x
  rw [included,through,Finset.mem_filter,Cone.member,part,ite_eq_right Bool.false_ne_true]
  exact and_congr_right fun g => by rw [compares h l g,not_lt]

theorem length_fp {P R : Bits → Bits} (f : P∈FP) (g : R∈FP) :
    FPPred (fun z => (R z).length=Shore.width (P z)) :=
  FPPred.eq (UnaryFn.length g) ((uniformCompactRowLength_unary 2).comp f)

theorem part_fp {P R X : Bits → Bits} (u b : ℕ) (i : Bool)
    (f : P∈FP) (g : R∈FP) (h : X∈FP) : FPPred (fun z => part u b i (P z) (R z) (X z)) := by
  cases i
  · exact (length_fp f h).and (preceding_fp u b f g h).not
  exact (length_fp f h).and (preceding_fp u b f h g)

def law (u b : ℕ) (i : Bool) (p r c x : Bits) :=
  c.length≤p.length^3 ∧ (part u b i p r x → pair (pair p c) x∈body)
def trial (u b : ℕ) (i : Bool) : Language :=
  {z | law u b i (pairFst (pairFst (pairFst z))) (pairSnd (pairFst (pairFst z)))
    (pairSnd (pairFst z)) (pairSnd z)}

theorem trial_fp (u b : ℕ) (i : Bool) : trial u b i∈P := by
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have y := mem_FP_comp x pairFst_mem_FP
  have r := mem_FP_comp x pairSnd_mem_FP
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have h := FPPred.le (UnaryFn.length c) ((UnaryFn.length y).pow_const 3)
  have q := part_fp u b i y r pairSnd_mem_FP
  obtain ⟨_,ok⟩ := contract
  have t : FPPred (fun a => pair (pair (pairFst (pairFst (pairFst a))) (pairSnd (pairFst a)))
      (pairSnd a)∈body) :=
    exists_decisionFn_of_mem_P (mem_P_preimage (mem_FP_pair (mem_FP_pair y c) pairSnd_mem_FP)
      ok.cheap)
  exact (h.and ((q.not.or t).of_iff fun a => imp_iff_not_or.symm)).mem_P

end
end KnotRoundTrip.Next.Shore.Pivot
