import FiberLex

/-! A single genuine empty fibre on the explicit formula, not a slice
whose answer or hidden key is supplied by an oracle. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Shores (SAT3 span side)
open Stars (W live vertex)
open scoped Classical
noncomputable section

def reject (x a b : W) := ¬candidate x a ∨ (candidate x b ∧ leading a b)

def matrix : Language := {z | reject (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)}

theorem matrix_P : matrix ∈ P := by
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact FPPred.mem_P ((candidate_fp x a).not.or
    ((candidate_fp x pairSnd_mem_FP).and (leading_fp a pairSnd_mem_FP)))

def radius : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
def source : Language := polyExistsLang radius matrix

theorem source_pair (x a : W) : pair x a ∈ source ↔ ¬best x a := by
  simp only [source,mem_polyExistsLang,matrix,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,
    radius,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  constructor
  · rintro ⟨b,_,bad|⟨cb,bigger⟩⟩ win
    · exact bad win.1
    · have len := win.1.1.trans cb.1.symm
      exact not_lt_of_ge (win.2 b cb) ((leading_iff _ _ len).mp bigger)
  · intro miss
    by_cases ca : candidate x a
    · have counter : ∃ b, candidate x b ∧ a<b := by
        by_contra! no
        exact miss ⟨ca,no⟩
      obtain ⟨b,cb,lt⟩ := counter
      have small : b.length ≤ 2*(pair x a).length+6 := by
        rw [cb.1,span,pair_length];omega
      exact ⟨b,small,Or.inr ⟨cb,(leading_iff _ _ (ca.1.trans cb.1.symm)).mpr lt⟩⟩
    · exact ⟨[],Nat.zero_le _,Or.inl ca⟩

def Built (x y : W) := Shores.linked y ∧ (∀ a, vertex y a ↔ a.length=span x) ∧
  ∀ a, vertex y a → (live y a ↔ ¬best x a)

theorem build : ∃ g ∈ FP, ∀ x, Built x (g x) := by
  have mem : source ∈ NP := exists_bound radius matrix_P
  obtain ⟨g,fp,ok⟩ := Shores.free_family mem Shores.span_fp
    (fun x => by unfold span;omega) (fun x => by unfold span;omega)
  refine ⟨g,fp,fun x => ?_⟩
  obtain ⟨l,len,e⟩ := ok x
  exact ⟨l,len,fun a valid => (e a valid).trans (source_pair x a)⟩

theorem missing {x y : W} (h : Built x y) (a : W) : Shores.hole y a ↔ best x a := by
  constructor
  · rintro ⟨v,no⟩
    exact not_not.mp (mt (h.2.2 a v).mpr no)
  · intro win
    have v := (h.2.1 a).mpr win.1.1
    exact ⟨v,fun yes => (h.2.2 a v).mp yes win⟩

theorem unique {x y : W} (h : Built x y) : ∃! a, Shores.hole y a := by
  simp_rw [missing h]
  exact max_unique x

theorem singleton {x y a : W} (h : Built x y) (u : Shores.hole y a) (b : W) :
    Shores.hole y b ↔ b=a :=
  ⟨fun v => (unique h).unique v u,fun e => e.symm ▸ u⟩

theorem pos {x y a : W} (h : Built x y) (u : Shores.hole y a) : 0 < a.length := by
  rw [(h.2.1 a).mp u.1,span]
  omega

theorem partner {x y a : W} (h : Built x y) (u : Shores.hole y a) :
    vertex y (flip a) ∧ live y (flip a) := by
  have v := (h.2.1 _).mpr ((len_flip _).trans ((h.2.1 _).mp u.1))
  exact ⟨v,Classical.byContradiction fun no =>
    free (pos h u) ((unique h).unique ⟨v,no⟩ u)⟩

theorem original_domain {x y : W} (h : Built x y) : Shores.domain y := by
  obtain ⟨a,u,_⟩ := unique h
  have size := (Stars.address_length u.1).trans ((h.2.1 _).mp u.1)
  refine ⟨⟨h.1,⟨a,u⟩,⟨flip a,(partner h u).2⟩⟩,?_,fun b c hb hc =>
    congrArg side ((unique h).unique hb hc)⟩
  rw [size,span];omega

theorem raw_pair {x y a : W} (h : Built x y) (u : Shores.hole y a) :
    (side a = true ↔ x ∈ SAT3) ∧ (verifies x a ↔ x ∈ SAT3) ∧
    (verifies x (flip a) ↔ x ∈ SAT3) ∧
    Static.value (Static.base y) a = 1 ∧
    Static.value (Static.base y) (flip a) ≠ 1 := by
  have v := answer ((missing h a).mp u)
  have next := partner h u
  refine ⟨v.1,v.2,?_,((h.1 a u.1).2.2.2).mpr u.2,
    fun yes => ((h.1 _ next.1).2.2.2).mp yes next.2⟩
  rw [verifies,carry];exact v.2

end
end BarrierRoundTrip.Thread

#print axioms BarrierRoundTrip.Thread.matrix_P
#print axioms BarrierRoundTrip.Thread.build
#print axioms BarrierRoundTrip.Thread.unique
#print axioms BarrierRoundTrip.Thread.original_domain
#print axioms BarrierRoundTrip.Thread.raw_pair
