import KernelRows

/-! An actual one-level square with all eight possible locations of the
unique live prefix. A constant polynomial-time solver already wins here. -/
namespace SecondExchange.Demo
open Weave.OddCube Complexity Complexity.SAT LivePairs CheckedMenu
open PNP.TriangleSimulation (signature inventory mem_inventory)
noncomputable section

def formula : CNF :=
  [[⟨true,0⟩,⟨true,0⟩,⟨true,0⟩],
   [⟨true,1⟩,⟨true,1⟩,⟨true,1⟩],
   [⟨true,2⟩,⟨true,2⟩,⟨true,2⟩]]

def q : Query := (formula.encode, [])

def candidate (a : Corner) : List Bool := [!a.1,!a.2.1,!a.2.2]
def A : Panel 7 := fun i j => candidate (add (e.symm i) (e.symm j))

private theorem accepted : ThreeSAT.Witness formula.encode [true,true,true] :=
  ⟨⟨formula,rfl,by decide,rfl⟩, (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (by decide)⟩

private theorem forced (a b c : Bool) :
    yes (formula.encode,[a,b,c]) ↔ [a,b,c] = [true,true,true] := by
  constructor
  · rintro ⟨w,⟨⟨f,h,_,ok⟩,_⟩,tail,rfl⟩
    have hf : formula = f := CNF.encode_injective h
    subst f
    cases a <;> cases b <;> cases c <;> first | rfl | exact (Bool.false_ne_true ok).elim
  · intro h
    rw [h]
    exact ⟨_,accepted,List.prefix_rfl⟩

theorem unique (i j : Slot 7) : yes (cell q A i j) ↔ j=i := by
  have xor_eq : ∀ a b : Corner, candidate (add a b) = [true,true,true] ↔ b=a := by
    decide +kernel
  exact (forced _ _ _).trans ((xor_eq (e.symm i) (e.symm j)).trans e.symm.injective.eq_iff)

theorem real : Realizes q A := by
  intro i
  exact ⟨⟨3,by decide,fun _ => ⟨List.nil_prefix,rfl⟩⟩,unique i⟩

private theorem separate (i : Slot 7) : Function.Injective (A i) := by
  have inj : ∀ a b : Corner, candidate a = candidate b → a=b := by decide +kernel
  intro j t eq
  have h := congrArg (add (e.symm i)) (inj _ _ eq)
  rw [add_left_cancel,add_left_cancel] at h
  exact e.symm.injective h

private theorem one_state (x y : List Bool) : signature 1 x = signature 1 y := by
  change (inventory 1).map (fun c => c.answer x) = (inventory 1).map (fun c => c.answer y)
  apply List.map_congr_left
  rintro ⟨d,m,t⟩ mem
  obtain ⟨_,lo,hi⟩ := mem_inventory.mp mem
  change 0 < m at lo
  change m ≤ 1 at hi
  obtain rfl : m = 1 := by omega
  exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))

theorem square : Square 1 q A :=
  ⟨real, fun _ _ => one_state _ _, separate, fun _ _ _ => one_state _ _⟩

theorem external : total K15Code.f (truthRow q A) = 1 :=
  total_truth q A real K15Code.f odd_k15

def early : Program := ⟨fun _ => [], constFn_mem_FP []⟩
def late : Program := ⟨fun _ => [true,true,true], constFn_mem_FP _⟩

private theorem empty_fails (p : List Bool) : ¬good early (formula.encode,p) := by
  rintro ⟨⟨⟨f,h,_,ok⟩,_⟩,_⟩
  have hf : formula = f := CNF.encode_injective h
  subst f
  exact Bool.false_ne_true ok

theorem clock :
    (¬good early q) ∧ (∀ i j, ¬good early (cell q A i j)) ∧
    good late q ∧ (∀ i j, good late (cell q A i j) ↔ j=i) := by
  refine ⟨empty_fails [],fun _ _ => empty_fails _,⟨accepted,List.nil_prefix⟩,?_⟩
  intro i j
  constructor
  · exact fun h => (unique i j).mp (CheckedMenu.sound _ _ h)
  · intro eq
    have h : A i j = [true,true,true] := (forced _ _ _).mp ((unique i j).mpr eq)
    refine ⟨accepted, ?_⟩
    change A i j <+: [true,true,true]
    rw [h]

theorem no_safe : ∀ d : Policy 7, ¬Safe 1 d q :=
  (swap 7 1 q).mpr ⟨A,real,square.2.1⟩

end
end SecondExchange.Demo

#print axioms SecondExchange.Demo.square
#print axioms SecondExchange.Demo.external
#print axioms SecondExchange.Demo.clock
#print axioms SecondExchange.Demo.no_safe
