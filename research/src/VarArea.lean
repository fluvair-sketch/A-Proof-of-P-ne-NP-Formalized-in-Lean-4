import GreedyCover
import Complexitylib.SAT.ThreeSAT.Headline
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! R distinct variable indices cost at least R² bits in the pinned
unary encoding. A satisfiable word therefore admits at least a 2^(-R)
fraction of the full-length candidate pool. -/
namespace VerifierLift.Area
noncomputable section
open scoped Classical
open Complexity Complexity.SAT Finset

def used (φ : CNF) := (φ.flatten.map Lit.var).toFinset

theorem odd_sum (S : Finset ℕ) : S.card^2 ≤ ∑ i ∈ S, (2*i + 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have ne : a ∉ s := fun h => (lt_irrefl _ (lt a h))
    have bound : s ⊆ range a := fun i h => mem_range.mpr (lt _ h)
    have le := card_le_card bound
    rw [card_range] at le
    rw [card_insert_of_notMem ne,sum_insert ne]
    rw [show (s.card+1)^2 = 2*s.card+1+s.card^2 by ring]
    omega

theorem lit_mass (ls : List Lit) :
    ∑ i ∈ (ls.map Lit.var).toFinset, (2*i+1) ≤ (Clause.encode ls).length := by
  induction ls with
  | nil => simp
  | cons a tail ih =>
    rw [List.map_cons,List.toFinset_cons,Clause.encode_cons,List.length_append,
      List.length_append,doubleBits_length,Lit.encodeRaw_length]
    by_cases h : a.var ∈ (tail.map Lit.var).toFinset
    · rw [insert_eq_of_mem h]
      omega
    · rw [sum_insert h]
      omega

theorem flat_len (φ : CNF) : (Clause.encode φ.flatten).length ≤ φ.encode.length := by
  have aux (a b : Clause) :
      (Clause.encode (a++b)).length = a.encode.length + b.encode.length := by
    induction a with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.cons_append,Clause.encode_cons,List.length_append,ih,add_assoc]
  induction φ with
  | nil => rfl
  | cons a φ ih =>
    rw [List.flatten_cons,aux,CNF.encode_cons,List.length_append,List.length_append]
    omega

theorem area (φ : CNF) : (used φ).card^2 ≤ φ.encode.length :=
  (odd_sum _).trans ((lit_mass φ.flatten).trans (flat_len φ))

theorem agree (φ : CNF) (w u : List Bool)
    (h : ∀ i ∈ used φ, Assignment.get u i = Assignment.get w i) :
    CNF.eval u φ = CNF.eval w φ := by
  have same (c : Clause) (hc : c ∈ φ) : Clause.eval u c = Clause.eval w c := by
    have eq (l : Lit) (hl : l ∈ c) : Lit.eval u l = Lit.eval w l :=
      Lit.eval_eq_of_agree _ _ _ (h _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨c,hc,hl⟩,rfl⟩)))
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval,List.any_eq_true]
    exact ⟨fun ⟨l,hl,yes⟩ => ⟨l,hl,(eq l hl).symm.trans yes⟩,
      fun ⟨l,hl,yes⟩ => ⟨l,hl,(eq l hl).trans yes⟩⟩
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval,List.all_eq_true]
  exact ⟨fun ok c hc => (same c hc).symm.trans (ok c hc),
    fun ok c hc => (same c hc).trans (ok c hc)⟩

abbrev Bin (n : ℕ) := Fin n → Bool
def accepts {n : ℕ} (x : Bin n) (u : Bin (n+1)) :=
  ThreeSAT.Witness (List.ofFn x) (List.ofFn u)

theorem wordGet {n : ℕ} (u : Bin n) (i : Fin n) :
    Assignment.get (List.ofFn u) i.val = u i := by simp [Assignment.get]

theorem fraction {n s : ℕ} (size : n ≤ s^2) (x : Bin n)
    (yes : List.ofFn x ∈ ThreeSAT.language) :
    Fintype.card (Bin (n+1)) ≤ 2^s *
      (univ.filter (accepts x)).card := by
  obtain ⟨w,⟨φ,src,len,sat⟩,syntaxOK⟩ := (ThreeSAT.mem_language_iff_witness _).mp yes
  rw [List.length_ofFn] at len
  have count := area φ
  rw [← src,List.length_ofFn] at count
  have le : (used φ).card ≤ s := by
    by_contra! no
    exact (not_lt_of_ge (count.trans size)) (Nat.pow_lt_pow_left no (by decide))
  let mix := fun (u : Bin (n+1)) (i : Fin (n+1)) =>
    if i.val ∈ used φ then Assignment.get w i.val else u i
  have p (u : Bin (n+1)) : accepts x (mix u) := by
    refine ⟨⟨φ,src,by simp,?_⟩,syntaxOK⟩
    refine (agree _ w _ ?_).trans sat
    intro i hi
    by_cases h : i < n+1
    · exact (wordGet (mix u) ⟨i,h⟩).trans (ite_eq_left hi)
    · have short : (List.ofFn (mix u)).length ≤ i := by rw [List.length_ofFn];omega
      simp only [Assignment.get,List.getElem?_eq_none short,
        List.getElem?_eq_none (show w.length ≤ i by omega)]
  let H := univ.filter (accepts x)
  let encode : Bin (n+1) → (↥(used φ) → Bool) × ↥H :=
    fun u => (fun a => Assignment.get (List.ofFn u) a.val,
      ⟨mix u,mem_filter.mpr ⟨mem_univ _,p u⟩⟩)
  have inj : Function.Injective encode := by
    intro u v e
    funext i
    by_cases h : i.val ∈ used φ
    · exact (wordGet u i).symm.trans
        ((congrFun (congrArg Prod.fst e) ⟨i.val,h⟩).trans (wordGet v i))
    · have eq : mix u = mix v := congrArg (fun p => p.2.val) e
      simpa only [mix,ite_eq_right h] using congrFun eq i
  have card := Fintype.card_le_of_injective encode inj
  simp only [Bin,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at card ⊢
  exact card.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))

end
end VerifierLift.Area
