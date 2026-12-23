import ThirdPrint

/-! Invert a failed *actual* KEEP. If the upstream predicate already
passes initiation and is inductive, no other trial kind is left. The
two alternatives below use the very same old row and ordered slots. -/
namespace CoastlineQ.NativeJoin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

variable (M : TM 1) (c : Cfg 1 M.Q) (d : ℕ) (A : BoolInv 2 M.Q) (on : Stage M.Q)

structure Core : Prop where
  seed : ∀ a : Loc, Function.Injective a → A 0 (viewMeta c) a (fun i => viewCell c (a i))=true
  transfer : LocalAdvance M c.input.cells d (asProp A)
  initially : on 0 (viewMeta c)=true → ∀ h, c.output.cells h≠Γ.one
  atHalt : ∀ t≤d, ∀ m : Meta M.Q, m.state=M.qhalt → on t m=true

def leak (r : Trial 2 M.Q) : Prop :=
  match r with
  | .closure t m a v =>
    t<d ∧ m.state≠M.qhalt ∧ Function.Injective a ∧ Consistent (extendAddr m a) v ∧
    prior (late A on) t m a v=true ∧
    late A on t m (heads m) (letters (v (.inr false)) (v (.inr true)))=true ∧
    on (t+1) (future M c m v)=true ∧
    ∃ i : Fin 2, ∃ h, a i = .out h ∧
      ((m.outHead≠0 ∧ h=m.outHead ∧
       (M.δ m.state (c.input.cells m.inputHead) (fun _ => v (.inr false))
          (v (.inr true))).2.2.1.toΓ=Γ.one) ∨
       (¬(m.outHead≠0 ∧ h=m.outHead) ∧ on t m=false ∧ v (.inl i)=Γ.one))
  | _ => False

variable {M c d A on}

theorem failure (core : Core M c d A on) (r : Trial 2 M.Q)
    (bad : testTrial M c d (late A on) r≠true) : leak M c d A on r := by
  cases r with
  | initial a =>
    apply False.elim
    apply bad
    simp only [testTrial]
    split
    · rename_i yes
      rw [late_iff]
      refine ⟨core.seed _ ((distinctB_correct _).mp yes),fun active => (pair_iff _ _).mpr ?_⟩
      intro i h eq
      simp only [eq,viewCell]
      exact core.initially active h
    · rfl
  | forbid t m a v =>
    apply False.elim
    apply bad
    simp only [testTrial]
    split
    · rename_i u
      obtain ⟨i,slot,one⟩ := (dangerB_correct _ _).mp u.2.2.2
      have neg : late A on t m a v≠true := by
        intro yes
        have g := ((late_iff _ _ _ _ _ _).mp yes).2 (core.atHalt t u.1 m u.2.1)
        exact (pair_iff _ _).mp g i 1 slot one
      simp [neg]
    · rfl
  | closure t m a v =>
    simp only [testTrial] at bad
    split at bad
    · rename_i valid
      split at bad
      · rename_i prev
        obtain ⟨lt,go,distinct,ok⟩ := valid
        have inj := (distinctB_correct _).mp distinct
        have consistent := (consistentB_correct _ _).mp ok
        have old : prior (late A on) t m a v=true := prev
        have left : prior A t m a v=true := by
          have e : late A on=meet A (fun t m a v => !on t m || safePair a v) := rfl
          rw [e,prior_meet,Bool.and_eq_true] at old
          exact old.1
        let u := fun i : Fin 2 => nextCell M c.input.cells m (v (.inr false))
          (v (.inr true)) (a i) (v (.inl i))
        have kept : A (t+1) (future M c m v) a u=true :=
          core.transfer t lt m a v go inj consistent (prior_at left)
        change late A on (t+1) (future M c m v) a u≠true at bad
        rw [ne_eq,late_iff] at bad
        have lost : ¬(on (t+1) (future M c m v)=true → safePair a u=true) :=
          fun h => bad ⟨kept,h⟩
        rw [pair_iff] at lost
        push Not at lost
        obtain ⟨active,i,h,slot,one⟩ := lost
        refine ⟨lt,go,inj,consistent,old,heads_available old,active,i,h,slot,?_⟩
        unfold u at one
        rw [slot,nextCell] at one
        split at one
        · rename_i z
          exact Or.inl ⟨z.1,z.2,one⟩
        · rename_i z
          have was : on t m=false := by
            apply Bool.eq_false_iff.mpr
            intro prevOn
            have target : late A on t m a (fun i => v (.inl i))=true :=
              prior_at old Sum.inl (fun _ _ h => h) inj
            exact (pair_iff _ _).mp (((late_iff _ _ _ _ _ _).mp target).2 prevOn) i h slot one
          exact Or.inr ⟨z,was,one⟩
      · exact False.elim (bad rfl)
    · exact False.elim (bad rfl)

theorem breaks (r : Trial 2 M.Q) (e : leak M c d A on r) :
    testTrial M c d (late A on) r≠true := by
  cases r with
  | initial => exact False.elim e
  | forbid => exact False.elim e
  | closure t m a v =>
    obtain ⟨lt,go,inj,cons,old,_,active,i,h,slot,reason⟩ := e
    have valid := And.intro lt (And.intro go (And.intro ((distinctB_correct _).mpr inj)
      ((consistentB_correct _ _).mpr cons)))
    simp only [testTrial]
    rw [ite_eq_left valid]
    change (if prior (late A on) t m a v then _ else true) ≠ true
    rw [ite_eq_left old]
    intro yes
    have g := ((late_iff _ _ _ _ _ _).mp yes).2 active
    have no := (pair_iff _ _).mp g i h slot
    rw [slot,nextCell] at no
    rcases reason with ⟨ne,e,w⟩|⟨l,_,w⟩
    · rw [ite_eq_left (And.intro ne e)] at no
      exact no w
    · rw [ite_eq_right l] at no
      exact no w

theorem precise (core : Core M c d A on) (r : Trial 2 M.Q) :
    (testTrial M c d (late A on) r≠true) ↔ leak M c d A on r :=
  ⟨failure core r,breaks r⟩

end
end CoastlineQ.NativeJoin
#print axioms CoastlineQ.NativeJoin.precise
