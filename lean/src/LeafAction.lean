import LeafInput
import LeafProbe

/-! Every public and reliable gate is subject to the following
alternative on every DP-positive pair: an actual discarded positive
ticket with the extra two units of cost, or a legal, accurate
acquisition at the same physical position and a correct new answer.
No finite precomputation or order of exploration is assumed. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

variable {g : W → W} {D : Gate} {T : ℕ → ℕ} {M : TM k}
open Cache (clock machine memory loading Verified)
structure lossOn (g : W → W) (D : Gate) (z a : W) : Prop where
  declined : a ∈ discarded (emit true z) (g (emit true z)) (D z)
structure errorOn (g : W → W) (D : Gate) (z a : W) : Prop where
  missed : lossOn g D z a
  positive : ThreeSAT.Witness (emit true z) (Shores.payload a)
  extra : 3≤price (emit true z) (g (emit true z)) (D z)

abbrev lost (g : W → W) (D : Gate) (u v : W) :=
  lossOn g D (exhibit u v true) (shared u v)
abbrev wrong (g : W → W) (D : Gate) (u v : W) :=
  errorOn g D (exhibit u v true) (shared u v)

theorem unwrap (b : ∀ x, Built x (g x)) (z : W) (D : Gate) :
    lossOn g D z (anchor z) ↔ D z (anchor z)=true ∧ trigger z :=
  (show lossOn g D z (anchor z) ↔
      anchor z∈discarded (emit true z) (g (emit true z)) (D z) from
    ⟨fun t => t.declined,fun t => ⟨t⟩⟩).trans (stale b D z)

theorem turns (u v : W) (d : Bool) :
    trigger (exhibit u v d) ↔ u∈SAT.language ∧ (d=true ∨ v∈SAT.language) :=
  (intrinsic ((canonical_iff _).mp (natural _ _ _)).1).symm.trans (meanings _ _ _)

theorem exact_loss (b : ∀ x, Built x (g x)) (u v : W) (D : Gate) :
    lost g D u v ↔ D (exhibit u v true) (shared u v)=true ∧ u∈SAT.language := by
  rw [lost,←same_address u v true,unwrap b,turns];simp

theorem increased {a : W} {E : W → Bool} (b : Built x y) (t : a∈discarded x y E) :
    3≤price x y E := (Turn.folded (d:=E) b).2.2.2.1.mpr ⟨a,t⟩

theorem report (b : ∀ x, Built x (g x)) {a : W} (l : lossOn g D z a)
    (p : ThreeSAT.Witness (emit true z) (Shores.payload a)) : errorOn g D z a :=
  ⟨l,p,increased (b _) l.declined⟩
theorem certifies (b : ∀ x, Built x (g x)) (l : lost g D u v) : wrong g D u v :=
  report (z:=exhibit u v true) (a:=shared u v) (D:=D) b l (votes u v true true).1
theorem denied (b : ∀ x, Built x (g x)) (s : reliable g true D)
    (n : ¬(u∈SAT.language ∧ (d=true ∨ v∈SAT.language))) :
    D (exhibit u v d) (shared u v)=true :=
  Plain.says_no (b _) ((Thread.missing (b _) _).mpr ((votes u v d true).2.2.mpr
    (fun r => n r.2))) _ (s _)

theorem changes (b : ∀ x, Built x (g x)) (s : reliable g true D)
    (p : u∈SAT.language) (q : v∉SAT.language) (n : ¬lost g D u v) (d : Bool) :
    d=true ↔ gateWord u v d∈accepts D := by
  rw [answer_at]
  cases d
  · rw [denied b s (show ¬(u∈SAT.language ∧ (false=true ∨ v∈SAT.language)) by simp [q])]
    decide
  have t : D (exhibit u v true) (shared u v)≠true :=
    fun r => n ((exact_loss b u v D).mpr ⟨r,p⟩)
  exact iff_of_true rfl (Bool.eq_false_iff.mpr t)

structure Witnessed (M : TM k) (T : ℕ → ℕ) (u v : W) : Prop where
  reachable : ∀ d, Verified M T (gateWord u v d) (spot u v) d
  previous : Cache.ahead M (gateWord u v false) (gateWord u v true) (spot u v)
  stable : ∀ t, spot u v+2≤t → ∀ a b,
    (machine M).reachesIn t ((machine M).initCfg (gateWord u v false)) a →
    (machine M).reachesIn t ((machine M).initCfg (gateWord u v true)) b →
    Cache.atBit M a (spot u v)≠Cache.atBit M b (spot u v)

theorem fork (b : ∀ x, Built x (g x)) (s : reliable g true D) (p : Public D) :
    ∃ n e, ∃ M : TM n, ∃ T,
    M.DecidesInTime (accepts D) T ∧ BigO (clock T) (·^e) ∧
    (machine M).DecidesInTime (accepts D) (clock T) ∧ Cache.physical (machine M) ∧
    ∀ u v, exhibit u v false∈decision M →
      wrong g D u v ∨ (¬lost g D u v ∧ Witnessed M T u v) := by
  obtain ⟨_,n,M,T,a,t⟩ := Set.mem_iUnion.mp (public_rule p)
  obtain ⟨e,h⟩ := Cache.poly t
  refine ⟨n,e,M,T,a,h,Cache.decides M a,Cache.schedule _,fun u v e => ?_⟩
  by_cases r : lost g D u v
  · exact .inl (certifies (D:=D) (u:=u) (v:=v) b r)
  obtain ⟨f,k⟩ := (actual M u v).mp e
  have c := Cache.live M (cut_at u v)
  exact .inr ⟨r,fun d => Cache.verifies M a (data u v d).2 (changes (u:=u) (v:=v) b s f k r d),
    c.1,c.2.2.2⟩
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
