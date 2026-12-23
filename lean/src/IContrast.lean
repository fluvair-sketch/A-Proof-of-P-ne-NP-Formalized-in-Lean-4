import IPublic

/-! Exactly two gates, same native formulas, public prefixes, endpoint
witnesses, dynamic play and Möbius constraints. They differ only at
one predetermined positive address on each off-diagonal panel. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT BarrierRoundTrip
open Inside (Data)
open Thread (Public Built)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open Guard (start)
open JointLink (linked Y)
open scoped Classical
noncomputable section
attribute [local irreducible] print
variable {k : ℕ} {g : W → W} {x y : W}

def extra : Gate := fun x a => rule x a || decide (a=start x)

theorem affordable : Public extra := by
  have e := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP Guard.start_fp)
  exact (public_rule.or e).of_iff fun z => by simp [extra]
theorem safe_extra (b : Built x y) : sound x y (extra x) :=
  fun a q e => safe b a q (Bool.or_eq_false_iff.mp e).1

theorem away {a : W} (h : a≠start x) : extra x a=rule x a := by simp [extra,h]
theorem specified (x : W) : extra x (start x)=true := by simp [extra]

theorem quiet (b : ∀ y, Built y (g y)) (u v : Data k) :
    let x := data u v
    exactSecond x (g x) (rule x) ∧
    (∀ w, linked w x (g x) (rule x)=0) ∧
    (∀ i, TwistWord.gain x (g x) rule i=0) ∧
    ¬ Witnessed g rule (Inside.source u v) := by
  let z := data u v
  have c := cost_one u v (b z)
  have m := (Plain.tight (b z) _).mp ⟨safe (b z),c⟩
  have yes := (ThreeSAT.mem_language_iff_witness z).mpr ⟨[],blank (Inside.blank u v)⟩
  refine ⟨(Register.characterization _ _ _).mpr m,
    fun w => (JointLink.connection (b z) (safe (b z)) w).2.1.mpr (.inl c),
    fun i => ((TwistWord.of_match (b z) m yes).2 i).2.1,?_⟩
  intro h
  exact (by decide : ¬(3:ℕ)≤1) (h.cost.trans_eq c)

theorem full_time (b : ∀ y, Built y (g y)) {n : ℕ} {M : TM n} {T S : ℕ → ℕ}
    (p : M.DecidesInTimeSpace (allow rule) T S) (k : ℕ) :
    64*k^7≤Multiple.exponent M (S (overall k))*T (overall k) := by
  rcases cost_or_signal b (fun x => safe (b x)) p k with ⟨u,v,h⟩|a
  · exact ((quiet b u v).2.2.2 h).elim
  exact a

theorem true_case (b : ∀ y, Built y (g y)) {u v : Data k} (ne : u≠v) :
    Witnessed g extra (Inside.source u v) :=
  (priced b (fun x => safe_extra (b x)) (Inside.blank u v)).mpr
    ⟨(conflict u v).mpr ne,specified _⟩

theorem unique_loss (b : ∀ y, Built y (g y)) {u v : Data k} (ne : u≠v) :
    let z := data u v
    discarded z (g z) (extra z)={start z} ∧
    TwistWord.surplus z (g z) extra={start z} := by
  let z := data u v
  have t := true_case b ne
  have one := cost_one u v (b z)
  have strict := (Plain.cheapest (b z) _).mp one
  have main : discarded z (g z) (extra z)={start z} := by
    apply Finset.Subset.antisymm
    · intro a h
      obtain ⟨p,e,l⟩ := Finset.mem_filter.mp h
      rw [Finset.mem_singleton]
      by_contra other
      exact Bool.false_ne_true ((strict _ p l).symm.trans ((away other).symm.trans e))
    exact Finset.singleton_subset_iff.mpr t.discardedStart
  obtain ⟨_,a,_⟩ := Thread.unique (b z)
  have yes := (ThreeSAT.mem_language_iff_witness z).mpr ⟨[],t.yes⟩
  have sub := (TwistWord.separate (b z) (safe_extra (b z)) yes a).2.2
  exact ⟨main,Finset.Subset.antisymm (sub.trans (by rw [main])) (Finset.singleton_subset_iff.mpr t.wrong)⟩

theorem loud (b : ∀ y, Built y (g y)) {u v : Data k} (ne : u≠v) :
    let z := data u v
    price z (g z) (extra z)=3 ∧ linked Y z (g z) (extra z)=16 ∧
    JointLink.span z (g z) (extra z) 0=6 ∧
    ¬exactSecond z (g z) (extra z) ∧
    ∀ i, Jones.Laurent.Coefficient (TwistWord.gain z (g z) extra i) (-48) := by
  let z := data u v
  obtain ⟨p,t⟩ := unique_loss b ne
  have c : price z (g z) (extra z)=3 := by rw [Plain.amount (b z),p,Finset.card_singleton]
  have s := safe_extra (b z)
  refine ⟨c,?_,?_,?_,?_⟩
  · rw [(JointLink.connection (b z) s Y).1,c];decide
  · rw [(JointLink.three (b z) s 0).2.1,c]
  · intro e
    have f := ((Plain.tight (b z) _).mpr ((Register.characterization _ _ _).mp e)).2
    exact (by decide : (3:ℕ)≠1) (c.symm.trans f)
  intro i
  have sat := (ThreeSAT.mem_language_iff_witness z).mpr ⟨[],blank (Inside.blank u v)⟩
  have r := (TwistWord.exact (b z) s sat i).2.2.2.2.1
  rw [t,Finset.card_singleton] at r
  simpa using r

theorem same (b : ∀ y, Built y (g y)) (u : Data k) : extra (data u u)=rule (data u u) := by
  funext a
  by_cases e : a=start (data u u)
  · subst a
    rw [specified]
    exact (required b (fun x => safe (b x)) (Inside.blank u u)
      (mt (conflict u u).mp (fun ne => ne rfl))).symm
  exact away e

end
end KnotRoundTrip.Next.Floor
