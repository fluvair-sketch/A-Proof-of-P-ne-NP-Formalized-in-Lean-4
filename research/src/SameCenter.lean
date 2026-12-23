import LiveFork

/-! # A single observation point has arbitrarily long representatives on each side

The two sides here are viable parents with opposite forced moves. Neither
side consists of dead parents. Passing from finite queries to a common limit
is what permits the representative formulas to vary and become arbitrarily large.
-/
namespace SameCenter
open PNP LivePairs OnePoint LiveFork FixedTests
open PNP.PrefixLanguage (Word)
open scoped Classical

/-- The formula itself cannot be frozen: otherwise finite-prefix isolation
would collapse the two opposed live representatives to a single query. -/
theorem not_real {z : Point} (hz : Switch z) (q : Query) : profile q ≠ z := by
  intro eq
  subst z
  obtain ⟨m,h⟩ := FiniteSplit.isolate q
  obtain ⟨x,hx,eqx⟩ := LimitPoint.recover entry _ hz.1 m
  obtain ⟨y,hy,eqy⟩ := LimitPoint.recover entry _ hz.2 m
  have ex : x = q := h x ((entry_eq m x q).mp eqx)
  have ey : y = q := h y ((entry_eq m y q).mp eqy)
  subst x;subst y
  exact Bool.false_ne_true ((hy.2 false).mp ((hx.2 false).mpr rfl))

theorem side_at {z : Point} (h : Switch z) (b : Bool) : z ∈ side (parents b) := by
  cases b
  · exact h.1
  · exact h.2

theorem avoid_point {z : Point} (h : Switch z) (q : Query) : ∃ m, profile q m ≠ z m :=
  Function.ne_iff.mp (not_real h q)

theorem words (N : ℕ) : ∃ s : Finset Word, ∀ w : Word, w.length ≤ N → w ∈ s := by
  induction N with
  | zero =>
    refine ⟨{[]},fun w hw => ?_⟩
    exact Finset.mem_singleton.mpr (List.eq_nil_of_length_eq_zero (by omega))
  | succ n ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨insert [] (s.image (List.cons false) ∪ s.image (List.cons true)),?_⟩
    rintro (_|⟨b,w⟩) le
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have mem := h w (by simpa using le)
      cases b
      · exact Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ mem))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ mem))

/-- One fixed center works beyond every bound on formula length. -/
theorem long {z : Point} (h : Switch z) (b : Bool) (k N : ℕ) :
    ∃ p : Query, Forced p b ∧ N < p.1.length ∧ ∀ j ≤ k, profile p j = z j := by
  choose m separate using avoid_point h
  obtain ⟨s,cover⟩ := words (N+1)
  let S := s ×ˢ s
  obtain ⟨p,hp,eq⟩ := realize (side_at h b) (max k (S.sup m))
  refine ⟨p,hp,?_,fun j le => eq j (le.trans (le_max_left _ _))⟩
  by_contra bound
  obtain ⟨w,hw,ext⟩ := positive hp
  have len := ext.length_le.trans (Complexity.SAT.ThreeSAT.witness_length_le p.1 w hw)
  have mem : p ∈ S := Finset.mem_product.mpr ⟨cover _ (by omega),cover _ (by omega)⟩
  exact separate p (eq _ ((Finset.le_sup (f:=m) mem).trans (le_max_right k _)))

/-- Both parents can be chosen on distinct formulas in the required order.
Their visible names up through depth k are fixed by z, not picked per decoder. -/
def Cross (a : Pair) := Forced a.1 false ∧ Forced a.2 true ∧ a.1.1.length < a.2.1.length

theorem pair_at {z : Point} (h : Switch z) (k N : ℕ) :
    ∃ a : Pair, Cross a ∧ N < a.1.1.length ∧
      ∀ j ≤ k, profile a.1 j = z j ∧ profile a.2 j = z j := by
  obtain ⟨p,hp,lp,ep⟩ := long h false k N
  obtain ⟨q,hq,lq,eq⟩ := long h true k p.1.length
  exact ⟨(p,q),⟨hp,hq,lq⟩,lp,fun j le => ⟨ep j le,eq j le⟩⟩

theorem different {a : Pair} (h : Cross a) : a.1.1 ≠ a.2.1 :=
  fun e => h.2.2.ne (congrArg List.length e)

theorem next_bit (k : ℕ) : ∃ m, ∀ p q, view m p = view m q →
    ∀ b, view k (child p b) = view k (child q b) := by
  obtain ⟨u,hu⟩ := LiveFork.change [false] k
  obtain ⟨v,hv⟩ := LiveFork.change [true] k
  refine ⟨max u v,fun p q e b => ?_⟩
  cases b
  · exact hu _ _ (lower (le_max_left _ _) e)
  · exact hv _ _ (lower (le_max_right _ _) e)

/-- Synchronous square on two real formula words, as far out as prescribed. -/
theorem square {z : Point} (h : Switch z) (k N : ℕ) :
    ∃ a : Pair, Cross a ∧ N < a.1.1.length ∧ same k a ∧
      ∀ b, view k (child a.1 b) = view k (child a.2 b) := by
  obtain ⟨m,hm⟩ := next_bit k
  obtain ⟨a,ha,len,eq⟩ := pair_at h (max m k) N
  have project (j : ℕ) (le : j ≤ max m k) : same j a :=
    (entry_eq _ _ _).mp ((eq j le).1.trans (eq j le).2.symm)
  exact ⟨a,ha,len,project k (le_max_right _ _),hm _ _ (project m (le_max_left _ _))⟩

/-- An equivalent single joint contact. Unlike the bare single-query
criterion, the admissible pairs have strictly increasing formula lengths. -/
theorem one_joint : ArithmeticTransfer.SourceTransfer ↔ JointLimit.Contact {a | Cross a} := by
  rw [JointLimit.paired_limit]
  constructor
  · intro src k
    obtain ⟨z,h⟩ := one_switch.mp src
    obtain ⟨a,ha,_,e,_⟩ := square h k 0
    exact ⟨a,ha,e⟩
  · intro h
    apply one_switch.mpr
    apply (same_limit (parents false) (parents true)).mpr
    intro k
    obtain ⟨a,ha,e⟩ := h k
    exact ⟨a.1,ha.1,a.2,ha.2.1,e⟩
end SameCenter
