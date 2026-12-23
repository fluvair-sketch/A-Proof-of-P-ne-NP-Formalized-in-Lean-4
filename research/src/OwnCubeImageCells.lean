import OwnCubeImage

/-! Direct Boolean cell queries. A nonzero full signed coefficient
    forces an accepting path which actually visits every address. -/
namespace CoastlineQ.Own.Cube.Image
open Complexity.CircuitCode
open BarrierRoundTrip
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

section Trace
variable {X : Type} [DecidableEq X]

def seen : Raw.Tree X → (X → Bool) → Finset X
  | .leaf _,_ => ∅
  | .ask x next,t => insert x (seen (next (t x)) t)

theorem seen_le (R : Raw.Tree X) (t : X → Bool) : (seen R t).card ≤ R.depth := by
  induction R with
  | leaf => exact le_rfl
  | ask x next ih =>
    rw [seen]
    exact (Finset.card_insert_le ..).trans
      ((Nat.succ_le_succ (ih (t x))).trans (Raw.Tree.next_le x next (t x)))

variable [Fintype X]

private theorem path (R : Raw.Tree X) (S : Finset X) (p : (X → Bool) → Bool)
    (stable : ∀ x ∉ S, ∀ t, p (Raw.toggle x t)=p t)
    (nz : Raw.mass (fun t => p t && R.run t) ≠ 0) :
    ∃ t, p t=true ∧ R.run t=true ∧ ∀ y, y∈S ∨ y∈seen R t := by
  induction R generalizing S p with
  | leaf b =>
    have valid : ∃ t, (p t && b)=true := by
      by_contra no
      have always (t : X → Bool) : (p t && b)=false :=
        Bool.eq_false_iff.mpr fun h => no ⟨t,h⟩
      apply nz
      simp only [Raw.mass,Raw.Tree.run,always,Bool.false_eq_true,ite_false,Finset.sum_const_zero]
    obtain ⟨t,yes⟩ := valid
    obtain ⟨live,result⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨t,live,result,fun y => Or.inl ?_⟩
    by_contra free
    apply nz
    apply Raw.cancel y
    intro u
    rw [Raw.Tree.run,Raw.Tree.run,stable y free]
  | ask x next ih =>
    let gate (b : Bool) (t : X → Bool) := p t && (t x == b)
    let value (b : Bool) := Raw.mass (fun t => gate b t && (next b).run t)
    have split : Raw.mass (fun t => p t && (Raw.Tree.ask x next).run t) =
        value false + value true := by
      unfold value Raw.mass
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      cases e : t x <;> simp [Raw.Tree.run,gate,e]
    have branch : ∃ b, value b≠0 := by
      by_contra! no
      exact nz (by rw [split,no,no,add_zero])
    obtain ⟨b,live⟩ := branch
    have keep : ∀ y ∉ insert x S, ∀ t, gate b (Raw.toggle y t)=gate b t := by
      intro y off t
      have ne : y≠x := fun e => off (e ▸ Finset.mem_insert_self ..)
      have outside : y∉S := fun h => off (Finset.mem_insert_of_mem h)
      unfold gate
      rw [stable y outside]
      simp [Raw.toggle,Ne.symm ne]
    obtain ⟨t,yes,result,all⟩ := ih b (insert x S) (gate b) keep live
    obtain ⟨prior,bit⟩ := Bool.and_eq_true_iff.mp yes
    have bitEq : t x=b := beq_iff_eq.mp bit
    refine ⟨t,prior,by rw [Raw.Tree.run,bitEq];exact result,?_⟩
    intro y
    rw [seen,bitEq]
    rcases all y with old|new
    · rcases Finset.mem_insert.mp old with rfl|mem
      · exact .inr (Finset.mem_insert_self ..)
      exact .inl mem
    exact .inr (Finset.mem_insert_of_mem new)

private theorem all_cells (R : Raw.Tree X) (nz : Raw.mass R.run ≠ 0) :
    ∃ t, R.run t=true ∧ seen R t=Finset.univ := by
  obtain ⟨t,_,hit,all⟩ := path R ∅ (fun _ => true) (fun _ _ _ => rfl) (by simpa using nz)
  exact ⟨t,hit,Finset.eq_univ_of_forall (fun y => (all y).resolve_left (Finset.notMem_empty y))⟩
end Trace

variable {E : ℕ} (b : Port.Board E) (e : Corner ↪ PNP.Replay.Slot E)

def values (C : Corner → RawCircuit) (a : Stack.Address 0 0) : Bool :=
  panel b e C a.2.2.1 a.2.1

def CellSolves (R : Raw.Tree (Stack.Address 0 0)) :=
  ∀ C, Paid b C → (R.run (values b e C)=true ↔ SecondExchange.total K15Code.f (panel b e C)=1)

theorem values_onto (can : Can b e) (t : Stack.Address 0 0 → Bool) :
    ∃ C, Paid b C ∧ values b e C=t := by
  obtain ⟨C,paid,eq⟩ := every_panel b e can (block (Stack.expand t))
  refine ⟨C,paid,?_⟩
  funext ⟨a,j,i,v⟩
  rw [values,←eq,address_eq a,address_eq v]
  rfl

theorem cells_iff (can : Can b e) (R : Raw.Tree (Stack.Address 0 0)) :
    CellSolves b e R ↔ ∀ t, R.run t=true ↔ Stack.accepts K15Code.f (Stack.expand t) := by
  constructor
  · intro h t
    obtain ⟨C,paid,rfl⟩ := values_onto b e can t
    rw [zero_iff]
    exact h C paid
  intro h C _
  exact (h (values b e C)).trans (zero_iff _)

/-- The budget for one Boolean cell per query on the actual panel image. -/
theorem cell_test (can : Can b e) (d : ℕ) :
    (∃ R : Raw.Tree (Stack.Address 0 0), R.depth≤d ∧ CellSolves b e R) ↔ 64≤d := by
  obtain ⟨lo,R,ok,hi⟩ := Stack.exact_depth SecondExchange.odd_k15 0 0
  constructor
  · rintro ⟨T,cap,works⟩
    exact (lo T ((cells_iff b e can _).mp works)).trans cap
  exact fun enough => ⟨R,hi.trans_le enough,(cells_iff b e can _).mpr ok⟩

/-- This witness is a single accepted panel of eight genuine codes. On it
    the path visits 64 distinct cells, even if the tree may repeat a query. -/
theorem cell_run (can : Can b e) (R : Raw.Tree (Stack.Address 0 0)) (ok : CellSolves b e R) :
    ∃ C, Paid b C ∧ SecondExchange.total K15Code.f (panel b e C)=1 ∧
      R.run (values b e C)=true ∧ seen R (values b e C)=Finset.univ ∧
      (seen R (values b e C)).card=64 := by
  have same : R.run=Stack.raw 0 0 := funext fun t =>
    Bool.eq_iff_iff.mpr (((cells_iff b e can R).mp ok t).trans
      (Stack.raw_iff SecondExchange.odd_k15 t).symm)
  obtain ⟨t,yes,all⟩ := all_cells R (by rw [same];exact Stack.nonzero 0 0)
  obtain ⟨C,paid,rfl⟩ := values_onto b e can t
  refine ⟨C,paid,(ok C paid).mp yes,yes,all,?_⟩
  rw [all,Finset.card_univ]
  exact Stack.size 0 0

end
end CoastlineQ.Own.Cube.Image
#print axioms CoastlineQ.Own.Cube.Image.cell_test
#print axioms CoastlineQ.Own.Cube.Image.cell_run
