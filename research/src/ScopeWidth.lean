import ScopeSyntax

/-! A positive width fails precisely when truncating one bounded word changes its verification. The outer scan is over ordinary word positions. The collapse premise is applied only to the existential test. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

open BarrierRoundTrip
variable {w : W}
def changes (x : W) (n : ℕ) (w : W) :=
  w.length≤x.length+1 ∧ ¬(ThreeSAT.Witness x w ↔ ThreeSAT.Witness x (w.take n))
theorem trim {i n : ℕ} (h : i<n) (w : W) :
    Assignment.get (w.take n) i=Assignment.get w i := by
  simp [Assignment.get,List.getElem?_take,h]
theorem head_eq (x : W) (g : ∀ i<n, a i=v i) :
    (save x a).take n=(save x v).take n := by
  apply List.ext_getElem
  · simp [save,Assignment.ofFn_length]
  intro i p q
  have t : i<n := p.trans_le (List.length_take_le _ _)
  simp only [List.getElem_take,save,Assignment.ofFn,List.getElem_map,List.getElem_range,g i t]
theorem variation (x : W) (n : ℕ) :
    (∃ w, changes x n w) ↔ ¬limit n (source x) := by
  constructor
  · rintro ⟨w,d,u⟩ h
    apply u
    rw [ticket,ticket,and_iff_right d,and_iff_right ((List.length_take_le' n w).trans d)]
    rw [h (Assignment.get (w.take n)) (Assignment.get w) (fun _ t => trim t _)]
  intro v
  by_contra g
  have b (a : TotalAssignment) :
      ThreeSAT.Witness x (save x a) ↔ ThreeSAT.Witness x ((save x a).take n) :=
    Classical.byContradiction fun p => g ⟨_,(Assignment.ofFn_length _ _).le,p⟩
  apply v
  intro a c t
  apply Bool.eq_iff_iff.mpr
  rw [←passes,←passes,b a,b c,head_eq x t]

def sample : Language :=
  {z | changes (pairFst (pairFst z)) ((pairSnd (pairFst z)).length+1) (pairSnd z)}
def gap : Language :=
  {z | ¬limit ((pairSnd z).length+1) (source (pairFst z))}
theorem verify {f g : W → W} (h : f∈FP) (k : g∈FP) :
    FPPred (fun z => ThreeSAT.Witness (f z) (g z)) := by
  have v : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (v.comp (mem_FP_pair h k)).of_iff fun _ => mem_pairLang_pair _ _ _
theorem cmp {p q : W → Prop} (h : FPPred p) (g : FPPred q) :
    FPPred (fun z => p z ↔ q z) :=
  ((h.not.or g).and (g.not.or h)).of_iff fun _ => by tauto
theorem sample_P : sample∈P := by
  have X := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have l := FPPred.le (UnaryFn.length pairSnd_mem_FP) ((UnaryFn.length X).add (UnaryFn.const 1))
  have u := (UnaryFn.index.comp pairFst_mem_FP).add (UnaryFn.const 1)
  have t := take_mem_FP pairSnd_mem_FP u
  exact FPPred.mem_P (l.and (cmp (verify X pairSnd_mem_FP) (verify X t)).not)
theorem gap_NP : gap∈NP := by
  apply mem_NP_of_linear_witness sample_P
  intro z
  simp only [sample,gap,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,←variation]
  exact ⟨fun ⟨w,h⟩ => ⟨w,h.1.trans (Nat.succ_le_succ (pairFst_length_le z)),h⟩,
    fun ⟨w,_,h⟩ => ⟨w,h⟩⟩
theorem before (φ : CNF) (i : ℕ) : ¬limit (i+1) φ ↔ i<width φ-1 := by
  constructor
  · intro h
    by_contra! k
    exact h (fun a b p => (spans φ).2 a b fun j l => p j (by omega))
  intro g h
  have f : width φ ≤ i+1 := Nat.find_min' _ ⟨Nat.succ_pos _,h⟩
  omega
theorem width_fp (eq : P=NP) : UnaryFn (fun x => width (source x)) := by
  have p : FPPred (fun z => z∈gap) := exists_decisionFn_of_mem_P (eq.symm ▸ gap_NP)
  refine (((UnaryFn.length id_mem_FP).count p).add (UnaryFn.const 1)).of_eq fun z => ?_
  have a : (Finset.range z.length).filter (fun i => i<width (source z)-1)=
      Finset.range (width (source z)-1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    have := fits z
    omega
  simp only [id_eq,gap,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,List.length_replicate,
    before,a,Finset.card_range]
  have := (spans (source z)).1
  omega

end
end KnotRoundTrip.Next.Scope
