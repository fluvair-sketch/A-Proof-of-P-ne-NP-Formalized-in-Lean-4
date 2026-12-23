import VLFibreCases

/-! Exact enumeration of the shortest source fibre. Preserve order
of clauses as one permutation. A trit per nonzero variable specifies
the location of its sole distinguishing literal. -/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Count (cost)
abbrev Digits (m : ℕ) := Fin m → Fin 3
variable {m : ℕ}

def place (d : Digits m) : Fin (m+1) → Fin 3 := Fin.cases 0 d
def block (d : Digits m) (i : Fin (m+1)) : Clause := piece i.val (place d i)
def form (p : Order m) (d : Digits m) : CNF := List.ofFn fun i => block d (p i)
def word (p : Order m) (d : Digits m) := (form p d).encode

theorem blocks (p : Order m) (d : Digits m) (c : Clause) :
    c ∈ form p d ↔ ∃ i, block d i = c := by
  rw [form,List.mem_ofFn]
  exact ⟨fun ⟨i,e⟩ => ⟨p i,e⟩,fun ⟨i,e⟩ =>
    ⟨p.symm i,by rw [p.apply_symm_apply,e]⟩⟩

theorem size (p : Order m) (d : Digits m) : (word p d).length = len m := by
  rw [word,form,block_len]
  simp only [block,piece_cost]
  exact (Equiv.sum_comp p (fun i => 14+2*i.val)).trans (minimum_sum m)

theorem realizes (p : Order m) (d : Digits m) : Shape m (form p d) := by
  refine ⟨?_,size _ _,fun w _ => ?_⟩
  · intro c h
    obtain ⟨i,rfl⟩ := (blocks _ _ c).mp h
    exact piece_len _ _
  · rw [CNF.eval,List.all_eq_true]
    have mem (i) : block d i ∈ form p d := (blocks _ _ _).mpr ⟨i,rfl⟩
    constructor
    · intro ok
      have z : Assignment.get w 0 = false := (forced_zero _ _).mp (ok _ (mem 0))
      exact fun i => (evaluate _ _ w z).mp (ok _ (mem i))
    · intro fix c h
      obtain ⟨i,rfl⟩ := (blocks _ _ c).mp h
      have z : Assignment.get w 0 = false := fix 0
      exact (evaluate _ _ w z).mpr (fix i)

theorem source (p : Order m) (d : Digits m) : word p d ∈ sourceSet m :=
  (meaning _).mpr ⟨_,rfl,realizes p d⟩

theorem complete (x : Word) (h : x ∈ sourceSet m) :
    ∃ (p : Order m) (d : Digits m), x = word p d := by
  obtain ⟨φ,rfl,ok⟩ := (meaning x).mp h
  obtain ⟨f,p,eq,all⟩ := tight ok
  choose loc spec using fun i => classify (all i).1 (all i).2
  let d : Digits m := fun i => loc i.succ
  have each (i : Fin (m+1)) : f i = block d i := by
    rw [spec,block]
    cases i using Fin.cases with
    | zero => exact (zero_piece _).trans (zero_piece _).symm
    | succ i => simp [place,d]
  exact ⟨p,d,by simp only [eq,word,form,each]⟩

theorem distinguish {p p' : Order m} {d d' : Digits m}
    (h : word p d = word p' d') : p=p' ∧ d=d' := by
  have e := List.ofFn_injective (CNF.encode_injective h :
    (List.ofFn fun i => block d (p i)) = List.ofFn fun i => block d' (p' i))
  have same : p=p' := Equiv.ext fun i => Fin.ext (index_eq (congrFun e i))
  subst p'
  refine ⟨rfl,?_⟩
  funext j
  have t := congrFun e (p.symm j.succ)
  simp only [p.apply_symm_apply,block] at t
  have u := place_eq (by simp) t
  simpa only [place,Fin.cases_succ] using u

theorem representation : sourceSet m = Set.range (fun t : Order m × Digits m => word t.1 t.2) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,d,e⟩ := complete x hx
    exact ⟨(p,d),e.symm⟩
  · rintro ⟨⟨p,d⟩,rfl⟩
    exact source p d

end
end VerifierLift.Fibre
