import KeepHeader

/-! Both retained orders are uniform functions of the compressed
board, without advice about which assignments might pass. -/
namespace KnotRoundTrip.Next.Shore.Paired
open Complexity Complexity.SAT Complexity.TM
open Coast.Native (decodeTrialBits trialBitLength deadline N wires consistentB_correct)
open Pick (desc arity splice tag date later right timeWord testRow node instant)
open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {n w t i j m : ℕ} {x y z r s c : Bits} {φ ψ : CNF}
  {a : TotalAssignment} {b : Bool} {p q : Space}

open Coast.Native (initialAddr closureOldAddressed readNatField nativeTrialDecodeState)
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNatBits_mem_FP)

theorem parse {Q : Type} {state : ℕ → Option Q} {q : Q} (g : 2<2^w)
    (good : state 2=some q) (b : Bool) :
    let r := shell w b
    decodeTrialBits (k:=2) w state r=some (.closure 0 ⟨q,1,1,1⟩ (initialAddr w r) Blend.ink) := by
  let r := shell w b
  have l : r.length=trialBitLength 2 w := length _ _
  have tag₀ : readNatField r 0 2=1 := rfl
  obtain ⟨x,y,i,j,k,_⟩ := fields w b g
  have z : decodeTrialBits (k:=2) w state r =
      some (.closure (readNatField r 2 w)
        ⟨q,readNatField r (2+2*w) w,readNatField r (2+3*w) w,readNatField r (2+4*w) w⟩
        (initialAddr w r) (closureOldAddressed w r)) := by
    unfold decodeTrialBits
    rw [ite_eq_right (not_ne_iff.mpr l)]
    dsimp only
    rw [tag₀]
    have u : state (readNatField r (2+w) w)=some q := by unfold r;rw [y];exact good
    simp only [u,Bind.bind,Option.bind]
    rfl
  unfold r at z
  rw [x,i,j,k,(addressed w b g).2.2] at z
  exact z
theorem issued (n : ℕ) (b : Bool) : Blend.echo n 0 b (shell (arity n) b) := by
  have k : 2<arity n := by unfold arity wires;omega
  have g : 2<2^arity n := lt_trans k Nat.lt_two_pow_self
  have z : nativeTrialDecodeState (desc n) 2=some (Blend.site n).state := rfl
  have e := parse g z b
  have a : initialAddr (k:=2) (arity n) (shell (arity n) b)=Blend.two n b := by
    obtain ⟨i,j,_⟩ := addressed (arity n) b g
    funext x
    fin_cases x
    · exact i.trans (by cases b <;> rfl)
    exact j.trans (by cases b <;> rfl)
  dsimp only at e
  rw [a] at e
  exact ⟨(length _ _).trans (shape _).symm,e⟩

theorem distinct (n : ℕ) : Function.Injective (shell (arity n)) := by
  intro d b h
  have e := (issued n d).2
  rw [h,(issued n b).2] at e
  exact Fork.separate (Blend.site n) (Coast.Native.Trial.closure.inj (Option.some.inj e)).2.2.1.symm

theorem fp {F : Bits → ℕ} (u : UnaryFn F) (b : Bool) :
    (fun x => shell (F x) b)∈FP := by
  have a := fixedNatBits_mem_FP u (UnaryFn.const 0)
  have c := fixedNatBits_mem_FP u (UnaryFn.const 1)
  have d := fixedNatBits_mem_FP u (UnaryFn.const 2)
  have h := Cobham.appendFn_mem_FP (constFn_mem_FP [b]) (Cobham.appendFn_mem_FP c
    (Cobham.appendFn_mem_FP (constFn_mem_FP [!b]) (Cobham.appendFn_mem_FP c (constFn_mem_FP ones))))
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [false,true]) (Cobham.appendFn_mem_FP a
    (Cobham.appendFn_mem_FP d (Cobham.appendFn_mem_FP c (Cobham.appendFn_mem_FP c
      (Cobham.appendFn_mem_FP c h)))))

end
end KnotRoundTrip.Next.Shore.Paired
