import HMotion

/-! Free addition of a prescribed number of common zero auxiliary
registers. The old program acts on its original coordinates only. -/
namespace KnotRoundTrip.Next.Universal.Hide
open scoped Classical
noncomputable section
variable {I : Type} (n : ℕ)

abbrev Larger (n : ℕ) (I : Type) := I ⊕ Fin (2^n)
def liftState (x : Net.State I) : Net.State (Larger n I) := Sum.elim x (fun _ => false)
def liftNet (w : List (Net.Gate I)) : List (Net.Gate (Larger n I)) :=
  w.map (Net.send Sum.inl Sum.inl_injective)

theorem restrict (w : List (Net.Gate I)) (x : Net.State I) :
    Net.run (liftNet n w) (liftState n x)=liftState n (Net.run w x) := by
  funext j
  rcases j with i|i
  · exact congrFun (Net.project (Sum.inl : I → Larger n I) Sum.inl_injective w (liftState n x)) i
  exact Net.outside (Sum.inl : I → Larger n I) Sum.inl_injective w (liftState n x) (.inr i)
    (fun _ => by simp)

theorem returns (w : List (Net.Gate I)) (x : Net.State I) :
    Net.run (liftNet n w) (liftState n x)=liftState n x ↔ Net.run w x=x := by
  rw [restrict]
  exact ⟨fun e => funext fun i => congrFun e (.inl i),congrArg _⟩

variable [Fintype I]

def tag (I : Type) [Fintype I] (k : ℕ) : Wire.Body (Larger n I) :=
  .inl (.inr ⟨k%(2^n),Nat.mod_lt _ (by positivity)⟩,false)
theorem different (I : Type) [Fintype I] {j k : ℕ} (a : j<2^n) (b : k<2^n) :
    tag n I j=tag n I k ↔ j=k := by
  simp [tag,Fin.ext_iff,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
theorem zero_inputs (x y : Net.State I) :
    zeros n (tag n I) (Switch.values (liftState n x)) (Switch.values (liftState n y)) :=
  fun _ _ => ⟨rfl,rfl⟩

def count (w : List (Net.Gate I)) (x y : Net.State I) (s : Bool) :=
  number n s (Link.layout _) (liftNet n w) (liftState n x) (liftState n y) (tag n I)
def diagram (w : List (Net.Gate I)) (x y : Net.State I) (s : Bool) :=
  let t := Link.layout (Larger n I)
  path t.through t.order (Wire.system t.route (liftNet n w)) n (tag n I)
    (Switch.values (liftState n x)) (Switch.values (liftState n y)) s
theorem changed (w : List (Net.Gate I)) (x y : Net.State I) :
    Switch.twoSites (diagram n w x y false) (diagram n w x y true) :=
  two _ _ _ _ _ _ _

theorem value_on (w : List (Net.Gate I)) (x y : Net.State I) (s : Bool) :
    let a := if s then y else x
    (count n w x y s:Small.F)=if Net.run w a=a then 6 else 1 := by
  dsimp only
  rw [count,counts _ _ _ _ _ _ _ (zero_inputs n x y)]
  cases s <;> simp only [ite_true,ite_false,Bool.false_eq_true,returns]

theorem measured (w : List (Net.Gate I)) (x y : Net.State I) :
    (count n w x y false:Small.F)=(Tally.colors (Link.layout _) w x:Small.F) ∧
    (count n w x y true:Small.F)=(Tally.colors (Link.layout _) w y:Small.F) := by
  simp [value_on,Tally.return_count]

theorem totalWidth (I : Type) [Fintype I] :
    Fintype.card (Wire.Pin (Larger n I)) ≤ 14+2*(Fintype.card I+2^n) := by
  obtain ⟨e,k,_⟩ := Wire.width (Larger n I)
  rw [e]
  have a : Fintype.card (Larger n I)=Fintype.card I+2^n := by simp [Larger]
  rw [a];omega

end
end KnotRoundTrip.Next.Universal.Hide
