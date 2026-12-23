import OwnTime

/-! Every interior-inductive circuit accepts every true nonterminal
two-cell observation, including cells beyond the traced head radius.
Only the initial head bounds in Negative.space are used. -/
namespace CoastlineQ.Own.Reach
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {P : Packet} {C : RawCircuit} {t : ℕ} {c : Cfg 1 P.D.toTM.Q}
  {A : BoolInv 2 P.D.toTM.Q} {B : ℕ}

/-- The codec allows any address up to B+d. Spend all spare width on
B, leaving the packet, time bound, and the actual heads unchanged. -/
theorem capacity (codec : Stop.Codec P)
    (space : ∃ b, metaAtMost b (viewMeta P.cfg) ∧ b+P.d < 2^P.w) :
    ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d = 2^P.w-1 ∧
      TrialCodecCovers (k:=2) B P.d P.w P.state := by
  obtain ⟨b,⟨i,w,o⟩,room⟩ := space
  let B := 2^P.w-1-P.d
  have le : b ≤ B := by unfold B;omega
  have full : B+P.d = 2^P.w-1 := Nat.sub_add_cancel (by omega)
  refine ⟨B,⟨i.trans le,w.trans le,o.trans le⟩,full,?_⟩
  apply trialCodecCovers_of_state_and_width P.state (fun q => q.val) codec.round
  · intro q
    exact lt_of_le_of_lt (Nat.le_of_lt_succ q.isLt) (Nat.pow_lt_pow_right (by decide) codec.fit)
  · omega

private def Holds (P : Packet) (A : BoolInv 2 P.D.toTM.Q) (B t : ℕ)
    (c : Cfg 1 P.D.toTM.Q) : Prop :=
  metaAtMost (B+t) (viewMeta c) ∧ c.input.cells=P.cfg.input.cells ∧
    (c.state≠P.D.toTM.qhalt → ∀ a : Addr, Function.Injective a →
      (∀ i, addressAtMost (B+P.d) (a i)) →
      A t (viewMeta c) a (fun i => viewCell c (a i)) = true)

private theorem init (codec : TrialCodecCovers (k:=2) B P.d P.w P.state)
    (base : metaAtMost B (viewMeta P.cfg)) (law : closed P A) : Holds P A B 0 P.cfg := by
  refine ⟨base,rfl,?_⟩
  intro go a inj fit
  obtain ⟨r,len,dec⟩ := codec (.initial a) fit
  have inside : Stop.interior P r := by
    rw [Stop.interior,dec]
    exact go
  have ok := law r ⟨len,inside⟩
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec,testTrial,ite_eq_left ((distinctB_correct _).mpr inj)] at ok
  exact ok

private theorem radius (p : ℕ) (d : Dir3) : moveIndex p d ≤ p+1 := by
  cases d <;> simp [moveIndex]
  omega

private theorem advance (codec : TrialCodecCovers (k:=2) B P.d P.w P.state)
    (law : closed P A) {p q : Cfg 1 P.D.toTM.Q} (step : P.D.toTM.step p=some q)
    (time : t<P.d) (old : Holds P A B t p) : Holds P A B (t+1) q := by
  obtain ⟨bounds,input,accept⟩ := old
  obtain ⟨copy,heads,letters⟩ := exactLocalStep step input
  have go := P.D.toTM.state_ne_qhalt_of_step step
  refine ⟨?_,copy,?_⟩
  · rw [heads]
    obtain ⟨i,w,o⟩ := bounds
    exact ⟨(radius _ _).trans (by omega),(radius _ _).trans (by omega),
      (radius _ _).trans (by omega)⟩
  intro live a inj fit
  let loc := extendAddr (viewMeta p) a
  let v : Fin 2 ⊕ Bool → Γ := fun i => viewCell p (loc i)
  have fits (i : Fin 2 ⊕ Bool) : addressAtMost (B+P.d) (loc i) := by
    cases i with
    | inl i => exact fit i
    | inr side =>
      cases side
      · exact bounds.2.1.trans (Nat.add_le_add_left time.le B)
      · exact bounds.2.2.trans (Nat.add_le_add_left time.le B)
  have prev : NativeJoin.prior A t (viewMeta p) a v = true := by
    apply (testAllKeep_iff _).mpr
    intro O mem
    dsimp only
    split
    · rename_i good
      exact accept go _ ((distinctB_correct _).mp good) (fun _ => fits _)
    · rfl
  have aligned : Consistent loc v := fun i j e => congrArg (viewCell p) e
  have valid : Staged.active P t (viewMeta p) a v :=
    ⟨time,go,(distinctB_correct _).mpr inj,(consistentB_correct _ _).mpr aligned⟩
  have state : viewMeta q = Staged.after P (viewMeta p) v := heads
  have values : (fun i => viewCell q (a i)) = Staged.contents P (viewMeta p) a v :=
    funext fun i => letters (a i)
  obtain ⟨r,len,dec⟩ := codec (.closure t (viewMeta p) a v) ⟨time,bounds,fit⟩
  have inside : Stop.interior P r := by
    rw [Stop.interior,dec]
    change (Staged.after P (viewMeta p) v).state≠P.D.toTM.qhalt
    rw [←state]
    exact live
  have ok := law r ⟨len,inside⟩
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at ok
  rw [state,values]
  exact (Stop.transition P A _ _ _ _).mp ok valid prev

/-- The claim uses only the interior checker. No output behavior is
required of this predicate at halt, and no final verdict is assumed. -/
theorem forced (codec : Stop.Codec P)
    (space : ∃ b, metaAtMost b (viewMeta P.cfg) ∧ b+P.d < 2^P.w)
    (law : closed P A) (r : P.D.toTM.reachesIn t P.cfg c)
    (time : t≤P.d) (go : c.state≠P.D.toTM.qhalt) (a : Addr)
    (inj : Function.Injective a) (fit : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    A t (viewMeta c) a (fun i => viewCell c (a i))=true := by
  obtain ⟨B,base,full,cover⟩ := capacity codec space
  have travel {u : ℕ} {p q : Cfg 1 P.D.toTM.Q} (path : P.D.toTM.reachesIn u p q) :
      ∀ j, j+u≤P.d → Holds P A B j p → Holds P A B (j+u) q := by
    induction path with
    | zero => exact fun _ _ h => h
    | @step p mid u q h _ ih =>
      intro j le before
      rw [show j+(u+1) = j+1+u by omega]
      exact ih (j+1) (by omega) (advance cover law h (by omega) before)
  have all := travel r 0 (by omega) (init cover base law)
  rw [Nat.zero_add] at all
  apply all.2.2 go a inj
  rw [full]
  exact fit

theorem must (codec : Stop.Codec P) (neg : Negative P.D P.w P.d P.cfg)
    (cand : candidate P C) (r : P.D.toTM.reachesIn t P.cfg c)
    (time : t≤P.d) (go : c.state≠P.D.toTM.qhalt) (a : Addr)
    (inj : Function.Injective a) (fit : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    inv P C t (viewMeta c) a (fun i => viewCell c (a i))=true :=
  forced codec neg.space cand.2 r time go a inj fit

end
end CoastlineQ.Own.Reach
#print axioms CoastlineQ.Own.Reach.capacity
#print axioms CoastlineQ.Own.Reach.forced
#print axioms CoastlineQ.Own.Reach.must
