import OutsideWall
import RingPoint

/-! A second family has the same four legal addresses and actual
diagonal witnesses. Two fixed constraints face the specific candidate
set of the first control. The free data may be an arbitrary SAT input.
The extra flag compares two boards with the same literal indices. -/
namespace Elevator.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
abbrev Bits := List Bool

def pins (b : Bool) : CNF :=
  [[Lit.negVar 3],[Lit.negVar 4],[Lit.pos 5],[⟨b,5⟩]]
def source (b : Bool) (φ : CNF) := pins b ++ φ.mapVar (·+6)
def board (b : Bool) (φ : CNF) := Static.pack (source b φ) 2

theorem room (b : Bool) (φ : CNF) : 2≤(source b φ).encode.length := by
  have l : 2≤(pins b).encode.length := by cases b <;> decide
  rw [source,CNF.encode_append,List.length_append];omega

theorem test (b : Bool) (α : TotalAssignment) : CNF.evalTotal α (pins b)=true ↔
    α 3=false ∧ α 4=false ∧ α 5=true ∧ b=true := by
  simp only [pins,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,
    List.any_nil,Lit.negVar,Lit.pos,Lit.evalTotal]
  cases α 3 <;> cases α 4 <;> cases α 5 <;> cases b <;> decide

def later (α : TotalAssignment) : TotalAssignment := fun i => α (i+6)
theorem renamed (φ : CNF) (α : TotalAssignment) :
    CNF.evalTotal α (φ.mapVar (·+6))=CNF.evalTotal (later α) φ := by
  simp only [CNF.evalTotal,CNF.mapVar,List.all_map]
  apply List.all_congr rfl
  intro c
  change Clause.evalTotal α (c.mapVar (·+6))=Clause.evalTotal (later α) c
  simp only [Clause.evalTotal,Clause.mapVar,List.any_map]
  rfl

theorem eval (b : Bool) (φ : CNF) (α : TotalAssignment) :
    CNF.evalTotal α (source b φ)=true ↔
    (α 3=false ∧ α 4=false ∧ α 5=true ∧ b=true) ∧ CNF.evalTotal (later α) φ=true := by
  rw [source,Pinned.eval_append,Bool.and_eq_true,test,renamed]

theorem possible (b : Bool) (φ : CNF) {a : Bits} (len : a.length=2) :
    TapeCuts.possible (source b φ) a ↔ b=true ∧ φ.Satisfiable := by
  constructor
  · rintro ⟨α,_,ok⟩
    obtain ⟨p,h⟩ := (eval b φ α).mp ok
    exact ⟨p.2.2.2,(CNF.satisfiable_iff_functionSatisfiable_internal _).mpr ⟨_,h⟩⟩
  · rintro ⟨hb,h⟩
    obtain ⟨β,ok⟩ := (CNF.satisfiable_iff_functionSatisfiable_internal _).mp h
    let α := fun i => if i<2 then TapeCuts.value a i else if i<6 then decide (i=5) else β (i-6)
    have eq : later α=β := by
      funext i
      simp only [later,α,ite_eq_right (show ¬i+6<2 by omega),ite_eq_right (show ¬i+6<6 by omega),
        Nat.add_sub_cancel]
    refine ⟨α,fun i lt => ite_eq_left (show i<2 by omega), (eval b φ α).mpr ?_⟩
    exact ⟨⟨rfl,rfl,rfl,hb⟩,eq.symm ▸ ok⟩

theorem shape (b : Bool) (φ : CNF) : Shores.linked (board b φ) ∧
    ∀ a, Stars.vertex (board b φ) a ↔ a.length=2 := by
  have len := Stars.fixed_length (source b φ) 2
  refine ⟨?_,len⟩
  intro a v
  have e := (len a).mp v
  have t := Cut.read_cut (source b φ) 2 (room b φ) (by decide) a e
    SecondExchange.odd_k15 SecondExchange.odd_k15
  unfold board
  rw [Static.base_pack]
  exact ⟨(Static.valid_iff _ _ (room b φ) (by decide) a).mpr e,
    ((Static.full _ _ (room b φ) (by decide)).1 a e).2.2.1,
    Cut.address _ _ (room b φ) a e,t.2.2.2.2.2.1⟩

theorem table (b : Bool) (φ : CNF) {a : Bits} (len : a.length=2) :
    Static.valid (board b φ) a ∧
    (Circuit.twoSides (board b φ) a ↔ b=true ∧ φ.Satisfiable) ∧
    (Circuit.completeAt (board b φ) a ↔ ¬(b=true ∧ φ.Satisfiable)) ∧
    (Static.value (Static.base (board b φ)) a=1 ↔ ¬(b=true ∧ φ.Satisfiable)) := by
  obtain ⟨l,q⟩ := shape b φ
  have v := (q a).mpr len
  have good := (l a v).1
  have t := Circuit.on_linked l v
  have side := t.1.trans ((Stars.support _ _ (room b φ) _ len).trans (possible b φ len))
  have closure := (Circuit.at_address good).1.trans (not_congr side)
  exact ⟨good,side,closure,t.2.2.symm.trans closure⟩

theorem language (b : Bool) (φ : CNF) :
    board b φ ∈ Circuit.closed ↔ ¬(b=true ∧ φ.Satisfiable) := by
  constructor
  · rintro ⟨a,p⟩
    have len := ((shape b φ).2 a).mp p.1.1
    exact (table _ _ len).2.2.1.mp p
  · exact fun h => ⟨_,(table b φ (a:=[false,false]) rfl).2.2.1.mpr h⟩

end
end Elevator.Screen
#print axioms Elevator.Screen.table
#print axioms Elevator.Screen.language
