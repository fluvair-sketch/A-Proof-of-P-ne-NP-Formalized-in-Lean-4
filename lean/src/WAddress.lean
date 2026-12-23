import JLocalGate
import VarArea

/-! The genuine compiled formula must read every address variable.
Otherwise flipping an unread bit at the hole produces a second hole.
This does not count unused witness suffixes as extra addresses. -/
namespace KnotRoundTrip.Next.Volume
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Built allowed)
open Stars (W vertex edge live stem)
open Shores (span)
open VerifierLift.Area (used)
open scoped Classical
noncomputable section
variable {x y : W} {φ : CNF}

theorem encoded (b : Built x y) : ∃ φ : CNF, pairFst y=φ.encode ∧ φ.Is3CNF := by
  obtain ⟨h,p,_⟩ := Thread.unique b
  have e := Plain.present b.1 p.1 Weave.OddCube.origin
  obtain ⟨⟨f,eq,_⟩,v⟩ : ThreeSAT.Witness (pairFst y) (Pinned.easy++h) := e.2.2.1
  exact ⟨f,eq,(ThreeSAT.Syntax.encode_mem_language_iff _).mp (eq ▸ v)⟩

theorem replace {l r : W} (p q : Bool) (φ : CNF) (h : l.length∉used φ) :
    CNF.eval (l++p::r) φ=CNF.eval (l++q::r) φ := by
  apply VerifierLift.Area.agree
  intro i hi
  have e : i≠l.length := fun a => h (a ▸ hi)
  cases p <;> cases q
  · rfl
  · exact (Shape.bit_swap _ _ _ e).symm
  · exact Shape.bit_swap _ _ _ e
  rfl

theorem needed (b : Built x y) (code : pairFst y=φ.encode) (j : ℕ) (lim : j<span x) :
    8+j∈used φ := by
  obtain ⟨h,t,_⟩ := Thread.unique b
  have len := (b.2.1 h).mp t.1
  have small : j<h.length := by omega
  let l := h.take j
  let r := h.drop (j+1)
  let bit := h[j]
  have size : l.length=j := by rw [show l=h.take j from rfl,List.length_take,min_eq_left small.le]
  have decompose : h=l++bit::r := by
    calc
      h = h.take (j+1)++h.drop (j+1) := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.take_succ_eq_append_getElem small,List.append_assoc];rfl
  let a := l++(!bit)::r
  have same : a.length=h.length := by
    conv_rhs => rw [decompose]
    simp [a]
  have ne : a≠h := by
    intro e
    have u := List.append_cancel_left (show l++(!bit)::r=l++bit::r from e.trans decompose)
    exact Bool.not_ne_self _ (List.cons.inj u).1
  have vertexA := (b.2.1 a).mpr (same.trans len)
  have on' : live y a := Classical.byContradiction fun off =>
    ne ((Thread.singleton b t a).mp ⟨vertexA,off⟩)
  obtain ⟨w,⟨_,⟨⟨ψ,c,fit,hit⟩,legal⟩,v,rfl⟩⟩ := on'
  change pairFst y=ψ.encode at c
  have eq := CNF.encode_injective (code.symm.trans c)
  subst ψ
  by_contra unused
  let p := PanelFormula.candidate Pinned.switch
  have no : (p++l).length∉used φ := by
    rwa [List.length_append,size,show p.length=8 from rfl]
  have both : CNF.eval (stem h++v) φ=CNF.eval (stem a++v) φ := by
    rw [stem,stem]
    conv_lhs => rw [decompose]
    simp only [a,List.append_assoc,List.cons_append]
    simpa only [p,List.append_assoc] using replace (l:=p++l) (r:=r++v) bit (!bit) φ no
  have length : (stem h++v).length=(stem a++v).length := by simp [stem,same]
  apply t.2
  exact ⟨stem h++v,t.1,⟨⟨φ,code,length.trans_le fit,both.trans hit⟩,legal⟩,List.prefix_append _ _⟩

def block (n : ℕ) := (Finset.range n).image (fun j => 8+j)
theorem cost (n : ℕ) :
    (∑ i∈block n, (2*i+1))=n^2+16*n := by
  rw [block,Finset.sum_image (by intro i _ j _ e;dsimp at e;omega)]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih];ring

theorem size (b : Built x y) :
    (span x)^2+16*span x≤(pairFst y).length := by
  obtain ⟨φ,code,_⟩ := encoded b
  have sub : block (span x) ⊆ used φ := by
    intro i m
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp m
    exact needed b code _ (Finset.mem_range.mp h)
  rw [code,←cost]
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
    ((VerifierLift.Area.lit_mass φ.flatten).trans (VerifierLift.Area.flat_len φ))

end
end KnotRoundTrip.Next.Volume
