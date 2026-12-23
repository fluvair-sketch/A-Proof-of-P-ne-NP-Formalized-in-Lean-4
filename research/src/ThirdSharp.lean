import ThirdCover

/-! Every one of the 65,536 slice tests can be the unique one
which fails. This is sharpness for this fixed family of address
checks, not a lower bound on arbitrary access to the public input. -/
namespace Elevator.Third.Slices
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def clause (s : Label) (i : Fin 16) : Clause :=
  let u : Lit := ⟨s i,i.val⟩
  [u,u,u]
def forced (s : Label) : CNF := (List.finRange 16).map (clause s)

theorem count : Fintype.card Label=65536 := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  decide

theorem shape (s : Label) : (forced s).Is3CNF := by
  intro c h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem values (s : Label) (β : TotalAssignment) :
    CNF.evalTotal β (forced s)=true ↔ ∀ i : Fin 16, β i.val=s i := by
  simp [forced,CNF.evalTotal,Clause.evalTotal,clause,Lit.evalTotal,List.all_eq_true]

theorem realization (s b : Label) : realized (forced s) b ↔ b=s := by
  constructor
  · rintro ⟨β,h,val⟩
    exact funext fun i => (h i).symm.trans ((values s β).mp val i)
  · rintro rfl
    let β := fun k => if h : k<16 then b ⟨k,h⟩ else false
    have e : ∀ i : Fin 16, β i.val=b i := by intro i;simp [β]
    exact ⟨β,e,(values b β).mpr e⟩

theorem one (s b : Label) : holds (forced s) b ↔ b≠s :=
  (slice _ _).trans (not_congr (realization s b))

theorem active (s : Label) : (forced s).Satisfiable :=
  Classical.byContradiction fun no => (one s s).mp ((cover _).mpr no s) rfl

theorem necessary (S : Set Label) :
    (∀ f : CNF, (∀ b∈S, holds f b) → Tail.base f∈Circuit.closed) ↔ S=Set.univ := by
  constructor
  · intro h
    ext s
    exact iff_of_true (Classical.byContradiction fun missed =>
      Tail.closed_no (active s) (h (forced s) (fun b hb => (one s b).mpr
        (fun eq => missed (eq ▸ hb))))) (Set.mem_univ _)
  · rintro rfl f all
    exact (meaning f).2.mpr (fun b => all b (Set.mem_univ _))

theorem exact3_fixed {φ : CNF} (h : φ.Is3CNF) (i : ℕ) : (CNF.to3Aux i φ).1=φ := by
  induction φ generalizing i with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨t,g⟩ := CNF.is3CNF_cons.mp h
    rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨e,more⟩⟩⟩⟩ <;> simp at t
    rw [CNF.to3Aux]
    simp only [Clause.to3CNF,ih g,List.cons_append,List.nil_append]

theorem kept (s : Label) : Screen.base (forced s).encode=forced s := by
  apply CNF.encode_injective
  rw [←Screen.encode,ThreeSAT.reduction,CNF.decode?_encode]
  exact congrArg CNF.encode (exact3_fixed (shape s) _)

end
end Elevator.Third.Slices
#print axioms Elevator.Third.Slices.count
#print axioms Elevator.Third.Slices.necessary
#print axioms Elevator.Third.Slices.kept
