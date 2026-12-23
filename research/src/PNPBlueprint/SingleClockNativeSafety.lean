import PNPBlueprint.SingleClockRawCheckpoint
import PNPBlueprint.SingleClockFixedQuadratic

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Asymptotics

inductive Writable where
  | work (i : Nat)
  | out (i : Nat)
  deriving DecidableEq

structure Meta (Q : Type) where
  state : Q
  inputHead : Nat
  workHead : Nat
  outHead : Nat

def viewMeta {Q : Type} (c : Cfg 1 Q) : Meta Q :=
  ⟨c.state,c.input.head,(c.work 0).head,c.output.head⟩

def viewCell {Q : Type} (c : Cfg 1 Q) : Writable → Γ
  | .work i => (c.work 0).cells i
  | .out i => c.output.cells i

def extendAddr {k : Nat} {Q : Type} (m : Meta Q)
    (a : Fin k → Writable) : Fin k ⊕ Bool → Writable
  | .inl j => a j
  | .inr false => .work m.workHead
  | .inr true => .out m.outHead

def rowIndex {k : Nat} : Fin k ⊕ Bool → Nat
  | .inl i => i.val
  | .inr false => k
  | .inr true => k+1

def Consistent {J : Type} (a : J → Writable) (v : J → Γ) : Prop :=
  ∀ i j, a i = a j → v i = v j

def moveIndex (p : Nat) : Dir3 → Nat
  | .left => p-1
  | .right => p+1
  | .stay => p

theorem moveIndex_head (t : Tape) (d : Dir3) : (t.move d).head = moveIndex t.head d := by
  cases d <;> rfl

abbrev LocalInv (k : Nat) (Q : Type) :=
  Nat → Meta Q → (Fin k → Writable) → (Fin k → Γ) → Prop

def nextMeta (tm : TM 1) (I : Nat → Γ) (m : Meta tm.Q) (wr or : Γ) : Meta tm.Q :=
  let a := tm.δ m.state (I m.inputHead) (fun _ => wr) or
  ⟨a.1,moveIndex m.inputHead a.2.2.2.1,
     moveIndex m.workHead (a.2.2.2.2.1 0),moveIndex m.outHead a.2.2.2.2.2⟩

def nextCell (tm : TM 1) (I : Nat → Γ) (m : Meta tm.Q) (wr or : Γ)
    (a : Writable) (old : Γ) : Γ :=
  let s := tm.δ m.state (I m.inputHead) (fun _ => wr) or
  match a with
  | .work i => if m.workHead ≠ 0 ∧ i = m.workHead then (s.2.1 0).toΓ else old
  | .out i => if m.outHead ≠ 0 ∧ i = m.outHead then s.2.2.1.toΓ else old

def AllLocal {k : Nat} {Q : Type} (A : LocalInv k Q) (t : Nat) (c : Cfg 1 Q) : Prop :=
  ∀ a : Fin k → Writable, Function.Injective a → A t (viewMeta c) a (fun j => viewCell c (a j))

/-- Local closure only gets an arity-k target and the two actual writable
reads. Repeated physical addresses must carry the same symbol. The antecedent
tests only distinct, ordered k-subsets of the extended row; it never quantifies extra tape
contents. A finite checker may bound positions separately. -/
def LocalAdvance {k : Nat} (tm : TM 1) (I : Nat → Γ)
    (deadline : Nat) (A : LocalInv k tm.Q) : Prop :=
  ∀ t < deadline, ∀ (m : Meta tm.Q) (a : Fin k → Writable)
    (v : Fin k ⊕ Bool → Γ),
    m.state ≠ tm.qhalt → Function.Injective a → Consistent (extendAddr m a) v →
    (∀ j : Fin k → Fin k ⊕ Bool,
      StrictMono (fun i => rowIndex (j i)) →
      Function.Injective (fun i => extendAddr m a (j i)) →
      A t m (fun i => extendAddr m a (j i)) (fun i => v (j i))) →
    A (t+1) (nextMeta tm I m (v (.inr false)) (v (.inr true))) a
      (fun i => nextCell tm I m (v (.inr false)) (v (.inr true)) (a i) (v (.inl i)))

/-- Forbid any admitted distinct tuple containing output cell 1 with
value one at a genuine halted state. -/
def RejectsHaltOne {k : Nat} (tm : TM 1) (deadline : Nat)
    (A : LocalInv k tm.Q) : Prop :=
  ∀ t ≤ deadline, ∀ (m : Meta tm.Q), m.state = tm.qhalt →
    ∀ (a : Fin k → Writable) (v : Fin k → Γ),
    Function.Injective a → (∃ i, a i = .out 1 ∧ v i = Γ.one) → ¬ A t m a v

private theorem tape_after (t : Tape) (s : Γ) (d : Dir3) (i : Nat) :
    (t.writeAndMove s d).cells i =
      if t.head ≠ 0 ∧ i = t.head then s else t.cells i := by
  by_cases h : t.head = 0 <;>
    simp [Tape.writeAndMove,Tape.move_cells,Tape.write,h,Function.update_apply]

/-- Exact decomposed update of one true native machine step. -/
theorem exactLocalStep {tm : TM 1} {c cf : Cfg 1 tm.Q} {I : Nat → Γ}
    (hn : tm.step c = some cf) (hi : c.input.cells = I) :
    cf.input.cells = I ∧
    viewMeta cf = nextMeta tm I (viewMeta c) (viewCell c (.work (c.work 0).head))
      (viewCell c (.out c.output.head)) ∧
    ∀ a, viewCell cf a = nextCell tm I (viewMeta c)
      (viewCell c (.work (c.work 0).head)) (viewCell c (.out c.output.head)) a (viewCell c a) := by
  have hnh := tm.state_ne_qhalt_of_step hn
  rw [TM.step, if_neg hnh] at hn
  have he := Option.some.inj hn
  rw [← he]
  have hw : (fun i : Fin 1 => (c.work i).read) = (fun _ => (c.work 0).read) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  have hw' : (fun i : Fin 1 => (c.work i).cells (c.work i).head) =
      (fun _ => (c.work 0).cells (c.work 0).head) := hw
  subst I
  refine ⟨Tape.move_cells _ _,?_,?_⟩
  · simp [viewMeta,viewCell,nextMeta,hw',Tape.read,moveIndex_head,Tape.writeAndMove,Tape.write_head]
  · intro a
    cases a <;>
      simp only [viewMeta,viewCell,nextCell,Tape.read,hw',tape_after] <;> rfl

theorem localStep_preservation {k : Nat} {tm : TM 1} {I : Nat → Γ}
    {d t : Nat} {A : LocalInv k tm.Q} (h : LocalAdvance tm I d A)
    {c cf : Cfg 1 tm.Q} (hs : tm.step c = some cf) (ht : t < d)
    (hi : c.input.cells = I) (ha : AllLocal A t c) :
    cf.input.cells = I ∧ AllLocal A (t+1) cf := by
  obtain ⟨hi',hMeta,hCell⟩ := exactLocalStep hs hi
  refine ⟨hi',?_⟩
  intro a hai
  let row := extendAddr (viewMeta c) a
  let v : Fin k ⊕ Bool → Γ := fun j => viewCell c (row j)
  have hv : Consistent row v := fun i j hij => congrArg (viewCell c) hij
  have hsub (j : Fin k → Fin k ⊕ Bool) (_ : StrictMono (fun i => rowIndex (j i)))
      (hj : Function.Injective (fun i => row (j i))) :
      A t (viewMeta c) (fun i => row (j i)) (fun i => v (j i)) :=
    ha (fun i => row (j i)) hj
  have hc := h t ht (viewMeta c) a v (tm.state_ne_qhalt_of_step hs) hai hv hsub
  rw [hMeta]
  convert hc using 1
  · rfl
  · funext i
    exact hCell (a i)

theorem localRun_preservation {k : Nat} {tm : TM 1} {I : Nat → Γ}
    {d : Nat} {A : LocalInv k tm.Q} (hc : LocalAdvance tm I d A)
    {n : Nat} {c cf : Cfg 1 tm.Q} (hr : tm.reachesIn n c cf) :
    ∀ t, t+n ≤ d → c.input.cells = I → AllLocal A t c →
      cf.input.cells = I ∧ AllLocal A (t+n) cf := by
  induction hr with
  | zero => intro t _ hi ha; simpa using And.intro hi ha
  | step hs hrest ih =>
    intro t ht hi ha
    obtain ⟨hi',ha'⟩ := localStep_preservation hc hs (by omega) hi ha
    have hh := ih (t+1) (by omega) hi' ha'
    convert hh using 2 <;> omega

/-- A real halt at the bound cannot report 1, when initiation, all local
closures, and the local forbidden test hold. No history certificate and no
guessed readonly symbols enter the inference. -/
theorem no_actual_accept_of_local_safety {k : Nat} {tm : TM 1}
    {A : LocalInv k tm.Q} {I : Nat → Γ} {d n : Nat} {c cf : Cfg 1 tm.Q}
    (hk : 0 < k) (hi : c.input.cells = I) (hInit : AllLocal A 0 c)
    (hLocal : LocalAdvance tm I d A) (hSafe : RejectsHaltOne tm d A)
    (hRun : tm.reachesIn n c cf) (hTime : n ≤ d) (hHalt : tm.halted cf) :
    cf.output.cells 1 ≠ Γ.one := by
  intro hbit
  have h := (localRun_preservation hLocal hRun 0 (by omega) hi hInit).2
  let a : Fin k → Writable := fun i => .out (i.val+1)
  have hai : Function.Injective a := by
    intro i j e
    apply Fin.ext
    have := Writable.out.inj e
    omega
  have hInv : A n (viewMeta cf) a (fun i => viewCell cf (a i)) := by
    simpa using h a hai
  exact hSafe n hTime (viewMeta cf) hHalt a _ hai
    ⟨⟨0,hk⟩,rfl,hbit⟩ hInv

/-- Semantic local proof object; no promise of a small circuit encoding is
part of this definition. Quantitative circuit realizability is a separate
obligation on any proposed short packet language. -/
def LocalSafeAt (k : Nat) (tm : TM 1) (deadline : Nat) (c : Cfg 1 tm.Q) : Prop :=
  ∃ A : LocalInv k tm.Q, AllLocal A 0 c ∧ LocalAdvance tm c.input.cells deadline A ∧
    RejectsHaltOne tm deadline A

/-- On actual compiler images of native polynomial deciders, at all
sufficiently late own pads, a sound local rejection proof implies true
membership in the fixed *native* diagonal language. No cofinal certificate
supply or PH membership is inferred. Arity may depend on the packet. -/
theorem compilerSafeAt_sound {j a : Nat} (D : TM j) (L : Language)
    (T : Nat → Nat) (hD : D.DecidesInTime L T) (hT : T =O (· ^ a)) :
    let M := nativePackedCompilerTM D
    ∃ N : Nat, ∀ pad ≥ N, ∀ k, 0 < k →
      LocalSafeAt k M.descOfTM.toTM (((selfPadded M pad).length+1)^2)
        (rawCompilerCheckpoint D (List.replicate pad false)) →
      selfPadded M pad ∈ TM.diagLang fixedNativeQuadraticClock := by
  dsimp only
  let M := nativePackedCompilerTM D
  obtain ⟨_,N,h⟩ := native_ownMutableCompiler_certificate D T hD hT
  refine ⟨N,?_⟩
  intro pad hp k hk hs
  let x := selfPadded M pad
  let b := nativePackedPrepCost (selfDesc M).length x.length x.length.bits.length
  have hRun := h pad hp
  obtain ⟨t,c,ht,hr,hh,hbit⟩ := hRun
  have hprep : M.reachesIn b (M.initCfg x)
      (nativeCompilerCheckpoint D M.descOfTM (List.replicate pad false)) :=
    nativeCompiler_checkpoint_exact D M.descOfTM (List.replicate pad false)
  have hb := M.reachesIn_le_halt hprep hr hh
  obtain ⟨c',hc',hr'⟩ := reachesIn_prefix_internal hr hb
  have he := TM.reachesIn_right_unique hprep hc'
  rw [← he] at hr'
  let cr := rawCompilerCheckpoint D (List.replicate pad false)
  obtain ⟨A,hinit,hclosure,hbad⟩ := hs
  have hshort : t-b ≤ ((selfPadded M pad).length+1)^2 := (Nat.sub_le t b).trans ht
  have hx : (M.descCfg c).output.cells 1 ≠ Γ.one :=
    no_actual_accept_of_local_safety hk (show cr.input.cells = cr.input.cells from rfl)
      hinit hclosure hbad (M.descOfTM_reachesIn hr') hshort
      ((M.descOfTM_halted c).mpr hh)
  exact (selfPadded_flip fixedNativeQuadraticClock_spec (h pad hp)).mpr
    (fun ha => hx (hbit.mp ha))

#print axioms compilerSafeAt_sound
#print axioms exactLocalStep
#print axioms no_actual_accept_of_local_safety
end PNPBlueprint.FixedAlternation.NativeSafety
