import CubeKAlias
import OwnCubeRings

/-! Multi-ring readout using the existential cell of the genuine gate.
All retained physical failures and the next one are fixed pointwise
by any change of representatives that preserves the tests. -/
namespace KnotRoundTrip.Next.Saturation.Drop
open Complexity CoastlineQ.Own.Port PNP.Replay
open CoastlineQ.Own.Cube FinalWeave.Cube FinalWeave.Kernel Feedback.Native
open scoped Classical
noncomputable section
variable {p c y : W} {f : W → W} {q : Polynomial ℕ}

theorem fixed_fault (one : Fault p c y) (law : Aliases.faithful p f) :
    f y=y := by
  have e := law y
  have bad := (one.2.2 y one.2.1).mpr rfl
  exact (one.2.2 _ (e.1.trans one.2.1)).mp (mt (e.2 c).mp bad)

theorem fixed_common (v : p∈Shore.dom) (no : p∉Shore.Q)
    (law : Aliases.faithful p f) (req : y∈forcedSet p) : f y=y := by
  obtain ⟨c,t⟩ := (mandatory_iff v no).mp (member.mp req)
  exact fixed_fault t law

theorem crossing (one : Fault p c y) {S : Finset W}
    (typed : ∀ x∈S, x.length=Shore.width p) :
    restrictTo p c S=normal (decide (y∈S)) := by
  by_cases h : y∈S
  · rw [decide_eq_true h]
    exact retained ((one.2.2 _ one.2.1).mpr rfl) h
  rw [decide_eq_false h]
  exact from_code ⟨one.1,fun x m => by
    have s := Finset.mem_toList.mp m
    exact Classical.byContradiction fun a => h (((one.2.2 x (typed _ s)).mp a) ▸ s)⟩

variable {E k : ℕ} {b : Board E} {A R : W → W} {S T : Finset W} {F : List (Finset W)}
theorem gathered (h : Contract q) (walk : Rings b A R k S F) (core : Core b.page T)
    (law : Aliases.faithful b.page f) :
    let c := Feedback.Native.print A b.page S.toList
    let y := reply A R b.page S.toList
    let p := b.page
    S⊆T ∧ S.image f=S ∧ y∈T ∧ y∉S ∧ f y=y ∧
    (∀ Z∈F, Z.image f=Z ∧ output (restrictTo p c Z)=1) ∧
    (∀ J⊆T, restrictTo p c (Finset.image f J)=normal (decide (y∈J))) ∧
    output (restrictTo p c S)=1 ∧
    restrictTo p c (insert y S)=folded q p c ∧
    restrictTo p c (T.image f)=folded q p c ∧
    output (folded q p c)=0xd93 := by
  let c := Feedback.Native.print A b.page S.toList
  let y := reply A R b.page S.toList
  obtain ⟨sub,hit⟩ := walk.in_every_core core
  have all (Z : Finset W) (u : Z⊆S) : Z.image f=Z := by
    have eq (z) (a : z∈Z) : f z=z :=
      fixed_common b.valid (negative core) law (walk.forced (u a))
    ext z
    constructor
    · intro hit
      obtain ⟨x,k,rfl⟩ := Finset.mem_image.mp hit
      rwa [eq x k]
    exact fun m => Finset.mem_image.mpr ⟨z,m,eq z m⟩
  have bad : ¬demand b.page c y := (walk.fault.2.2 _ walk.fault.2.1).mpr rfl
  have endAt := on_bad h (negative core) walk.pass.1
  refine ⟨sub,all _ le_rfl,hit,walk.outside,fixed_fault walk.fault law,fun Z m => ?_,
    fun J inc => (normalize law J c).trans
      (crossing walk.fault (fun _ z => core.typed _ (inc z))),
    (congrArg output (from_code walk.pass)).trans words.1,
    (retained bad (Finset.mem_insert_self y S)).trans endAt.symm,
    (normalize law T c).trans ((whole core walk.pass.1).trans endAt.symm),
    (congrArg output endAt).trans words.2⟩
  have inc := (walk.each Z m).2.1
  refine ⟨all Z inc,?_⟩
  have good : agrees b.page c Z.toList :=
    ⟨walk.pass.1,fun z u => walk.pass.2 z (Finset.mem_toList.mpr (inc (Finset.mem_toList.mp u)))⟩
  exact (congrArg output (from_code good)).trans words.1

end
end KnotRoundTrip.Next.Saturation.Drop
