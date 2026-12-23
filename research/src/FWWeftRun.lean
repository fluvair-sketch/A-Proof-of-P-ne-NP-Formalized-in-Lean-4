import FWQuantJoint

/-! Reassign two external vector labels before choosing the mask.
    Equality refers to the complete arithmetic replay. This claim
    imposes no equality on the full configurations of the machines. -/
namespace FinalWeave.WeftRun
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own.Cube.OriginCut
open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open Pairs (Input)
open Paid (Vec)
open scoped Classical
noncomputable section
variable {p z z' : Bits} {n E : ℕ}

theorem same_answers (s : Supply) (P : Pairs p n) (f g : Slot E → Input n)
    (injF : Function.Injective f) (injG : Function.Injective g)
    (sat : z∈SAT.language) (sat' : z'∈SAT.language) :
    Refund.answers s P z f = Refund.answers s P z' g := by
  funext k
  ext i j
  by_cases early : k≤n+n
  · simp only [Refund.answers,Matrix.of_apply,IndexSAT.Switch.before _ _ _ _ _ early,
      sat,sat',or_true,ite_true]
  simp only [Refund.answers,Matrix.of_apply,IndexSAT.Switch.after _ _ _ _ _ (lt_of_not_ge early),
    injF.eq_iff,injG.eq_iff]

theorem same_run (s : Supply) (P : Pairs p n) (f g : Slot E → Input n)
    (injF : Function.Injective f) (injG : Function.Injective g)
    (sat : z∈SAT.language) (sat' : z'∈SAT.language)
    (S : Finset (Slot E)) (d d' : Bool) :
    Press.replay s P z f S d = Press.replay s P z' g S d' := by
  unfold Press.replay
  rw [same_answers s P f g injF injG sat sat',
    Press.observed s P z f S d injF sat,Press.observed s P z' g S d' injG sat']

theorem pin_injective : Function.Injective (@Mask.pin E) := by
  intro i j eq
  by_contra ne
  have one := congrFun eq i
  simp [Mask.pin,ne] at one

theorem embedding (x y : Vec E) (ne : x≠y) (i j : Slot E) (apart : i≠j) :
    ∃ a : Slot E ↪ Vec E, a i=x ∧ a j=y := by
  let m := Equiv.swap (Mask.pin i) x
  let t := Equiv.swap (m (Mask.pin j)) y
  have at_i : m (Mask.pin i)=x := Equiv.swap_apply_left _ _
  have diff : x≠m (Mask.pin j) := fun eq =>
    apart (pin_injective (m.injective (at_i.trans eq)))
  refine ⟨⟨t ∘ m ∘ Mask.pin,t.injective.comp (m.injective.comp pin_injective)⟩,?_,?_⟩
  · change t (m (Mask.pin i))=x
    rw [at_i]
    exact Equiv.swap_apply_of_ne_of_ne diff ne
  exact Equiv.swap_apply_left _ _

theorem place (s : Supply) (P : Pairs p n) (f : Slot E → Input n)
    (injF : Function.Injective f) (sat : z∈SAT.language)
    (code : Vec E → Input n) (inj : Function.Injective code)
    (x y : Vec E) (ne : x≠y) (i j : Slot E) (apart : i≠j) :
    ∃ g : Slot E → Input n, Function.Injective g ∧ g i=code x ∧ g j=code y ∧
      (∀ k, ∃ v, g k=code v) ∧
      ∀ z'∈SAT.language, ∀ S d d', Press.replay s P z f S d=Press.replay s P z' g S d' := by
  obtain ⟨a,left,right⟩ := embedding x y ne i j apart
  have injG := inj.comp a.injective
  exact ⟨code ∘ a,injG,congrArg code left,congrArg code right,
    fun k => ⟨a k,rfl⟩,fun _ sat' => same_run s P f _ injF injG sat sat'⟩

end
end FinalWeave.WeftRun
#print axioms FinalWeave.WeftRun.same_answers
#print axioms FinalWeave.WeftRun.same_run
#print axioms FinalWeave.WeftRun.embedding
#print axioms FinalWeave.WeftRun.place
