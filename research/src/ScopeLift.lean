import ScopeRadix

/-! The original literals move to even coordinates. Each odd coordinate may be turned on only when its three literals agree with the data. They can all be turned off simultaneously. None of the answers is placed in the formula by the constructor. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

def old (a : TotalAssignment) : TotalAssignment := fun i => a (2*i)
def merge (a b : TotalAssignment) : TotalAssignment :=
  fun i => if i%2=0 then a (i/2) else b (i/2)
theorem old_merge (a b : TotalAssignment) : old (merge a b)=a := by
  funext i
  simp [old,merge]
theorem odd_merge (a b : TotalAssignment) (i : ℕ) : merge a b (2*i+1)=b i := by
  rw [merge,ite_eq_right (by omega),show (2*i+1)/2=i by omega]
def pin (t : Probe n) (r : Mark n) : Clause :=
  [.negVar (site t),.negVar (site t),⟨r.2,2*r.1.val⟩]
def task (t : Probe n) : CNF := [pin t t.1,pin t t.2.1,pin t t.2.2]
def guards (n : ℕ) := (Finset.univ : Finset (Probe n)).toList.flatMap task
def raw (n : ℕ) (φ : CNF) := φ.mapVar (2*·) ++ guards n
def obeys (n : ℕ) (a : TotalAssignment) :=
  ∀ t : Probe n, a (site t)=true → marked (old a) t
theorem typed (n : ℕ) (v : φ.Is3CNF) : (raw n φ).Is3CNF := by
  intro c t
  rcases List.mem_append.mp t with t|t
  · obtain ⟨d,f,rfl⟩ := List.mem_map.mp t
    rw [Clause.mapVar,List.length_map,v _ f]
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp t
  simp only [task,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> rfl
theorem old_eval (a : TotalAssignment) (φ : CNF) :
    CNF.evalTotal a (φ.mapVar (2*·))=CNF.evalTotal (old a) φ := by
  simp only [CNF.evalTotal,CNF.mapVar,List.all_map]
  congr 1
  funext c
  simp only [Function.comp_apply,Clause.mapVar,Clause.evalTotal,List.any_map]
  rfl
theorem literal (a : TotalAssignment) (t : Probe n) (r : Mark n) :
    Clause.evalTotal a (pin t r)=true ↔
      (a (site t)=true → observed (old a) r) := by
  simp only [pin,observed,old,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,
    Lit.negVar,Bool.or_eq_true,beq_iff_eq]
  grind
theorem guard_eval (n : ℕ) (a : TotalAssignment) :
    CNF.evalTotal a (guards n)=true ↔ obeys n a := by
  simp only [CNF.evalTotal,guards,List.all_flatMap,List.all_eq_true,Finset.mem_toList,
    Finset.mem_univ,true_implies,obeys,task,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h t d
    exact ⟨(literal _ _ _).mp (h t _ (.inl rfl)) d,
      (literal _ _ _).mp (h t _ (.inr (.inl rfl))) d,(literal _ _ _).mp (h t _ (.inr (.inr rfl))) d⟩
  rintro h t c (rfl|rfl|rfl)
  · exact (literal _ _ _).mpr fun b => (h t b).1
  · exact (literal _ _ _).mpr fun b => (h t b).2.1
  · exact (literal _ _ _).mpr fun b => (h t b).2.2
theorem actual (n : ℕ) (φ : CNF) (a : TotalAssignment) :
    CNF.evalTotal a (raw n φ)=true ↔ CNF.evalTotal (old a) φ=true ∧ obeys n a := by
  rw [raw]
  have h (x y : CNF) :
      CNF.evalTotal a (x++y)=true ↔ CNF.evalTotal a x=true ∧ CNF.evalTotal a y=true := by
    simp [CNF.evalTotal]
  rw [h,old_eval,guard_eval]
def off (a : TotalAssignment) := merge a (fun _ => false)
theorem accepts (h : CNF.evalTotal a φ=true) (n : ℕ) :
    CNF.evalTotal (off a) (raw n φ)=true := by
  rw [actual,off,old_merge]
  exact ⟨h,fun t q => (Bool.false_ne_true ((odd_merge _ _ _).symm.trans q)).elim⟩
theorem literalize (t : Probe n) :
    (∃ b, CNF.evalTotal b (raw n φ)=true ∧ b (site t)=true) ↔ reaches φ t := by
  constructor
  · rintro ⟨b,r,f⟩
    obtain ⟨k,w⟩ := (actual _ _ _).mp r
    exact ⟨_,k,w _ f⟩
  rintro ⟨b,k,w⟩
  let mark := fun i => decide (i=index t)
  refine ⟨merge b mark,?_,(odd_merge _ _ _).trans (decide_eq_true rfl)⟩
  rw [actual,old_merge]
  refine ⟨k,fun i a => ?_⟩
  have g : index i=index t := of_decide_eq_true ((odd_merge _ _ _).symm.trans a)
  have p : i=t := site_inj (by rw [site,site,g])
  rw [p,old_merge]
  exact w

end
end KnotRoundTrip.Next.Scope
