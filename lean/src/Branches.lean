import Checker
import Transport

/-!
# Local choice, two distinct child boundaries, and one parent point

At a partially filled problem an admissible policy may stop at a witness,
and need only keep one live option open otherwise. Failure of even this
one-bit task in a single neighborhood germ is equivalent to R1.
-/
namespace Branches
open Filter Topology PNP LivePairs OnePoint LiveFork SameCenter FixedTests
open PNP.PrefixLanguage (Word)
open Complexity.SAT.ThreeSAT (Witness)
open scoped Classical

/-- There is one next bit which works on every viable, unfinished parent in
one neighborhood. Ties are free, and dead parents impose no condition. -/
def LocalMove (z : Point) : Prop :=
  ∃ U ∈ 𝓝 z, ∃ b : Bool, ∀ q : Query, profile q ∈ U → yes q →
    ¬ Witness q.1 q.2 → yes (child q b)

theorem missing {q : Query} {b : Bool} (live : yes q) (unfin : ¬ Witness q.1 q.2)
    (no : ¬ yes (child q b)) : Forced q (!b) := by
  obtain ⟨w,hw,t,hw'⟩ := live
  cases t with
  | nil => rw [List.append_nil] at hw';exact (unfin (hw'.symm ▸ hw)).elim
  | cons i t =>
    have hit : yes (child q i) := ⟨w,hw,t,(List.append_assoc _ _ _).trans hw'⟩
    have uniq (j) (h : yes (child q j)) : j = (!b) :=
      (by decide : ∀ a c : Bool, a ≠ c → a = (!c)) j b (fun e => no (e ▸ h))
    refine ⟨unfin,fun j => ⟨uniq j,fun e => ?_⟩⟩
    exact ((uniq i hit).trans e.symm) ▸ hit

theorem local_iff (z : Point) : Switch z ↔ ¬ LocalMove z := by
  constructor
  · rintro sw ⟨U,hU,b,go⟩
    obtain ⟨_,mem,q,forced,rfl⟩ := mem_closure_iff_nhds.mp (side_at sw (!b)) U hU
    have eq := (forced.2 b).mp (go q mem (positive forced) forced.1)
    exact (by decide : ∀ i : Bool, i ≠ (!i)) b eq
  · intro stuck
    have side' (b : Bool) : z ∈ side (parents b) := by
      apply mem_closure_iff_nhds.mpr
      intro U hU
      by_contra empty
      apply stuck
      refine ⟨U,hU,!b,fun q mem live unfin => ?_⟩
      by_contra no
      have forced := missing live unfin no
      rw [Bool.not_not] at forced
      exact empty ⟨_,mem,q,forced,rfl⟩
    exact ⟨side' false,side' true⟩

theorem one_local_failure : ArithmeticTransfer.SourceTransfer ↔ ∃ z, ¬ LocalMove z := by
  rw [one_switch]
  exact exists_congr local_iff

/-- Extension to a particular limit point. Descriptions use genuine
coordinate cylinders and do not choose a truth value on the boundary. -/
def ImageAt (z : Point) (g : Query → Query) (y : Point) : Prop :=
  ∀ k, ∃ m, ∀ p, profile p m = z m → profile (g p) k = y k

theorem image_for {z : Point} (sw : Switch z) (g : Query → Query)
    (continuous : ∀ k, ∃ m, ∀ p q, view m p = view m q → view k (g p) = view k (g q)) :
    ∃! y, ImageAt z g y := by
  choose m agree using continuous
  have existsAt (k : ℕ) : ∃ p, profile p (m k) = z (m k) := by
    obtain ⟨p,_,e⟩ := LimitPoint.recover entry _ sw.1 (m k)
    exact ⟨p,e⟩
  choose x hx using existsAt
  let y : Point := fun k => profile (g (x k)) k
  have ok : ImageAt z g y := by
    intro k
    refine ⟨m k,fun p e => ?_⟩
    exact (entry_eq _ _ _).mpr (agree k p (x k) ((entry_eq _ _ _).mp (e.trans (hx k).symm)))
  refine ⟨y,ok,?_⟩
  intro y' ok'
  funext k
  obtain ⟨a,ha⟩ := ok' k
  obtain ⟨b,hb⟩ := ok k
  obtain ⟨p,_,hp⟩ := realize sw.1 (max a b)
  exact (ha p (hp a (le_max_left _ _))).symm.trans (hb p (hp b (le_max_right _ _)))

theorem image_side {z y : Point} {g : Query → Query} (hy : ImageAt z g y)
    {P N : Set Query} (hp : z ∈ side P) (map : ∀ p ∈ P, g p ∈ N) : y ∈ side N := by
  choose m hm using hy
  choose x hx ex using (fun n => realize hp n)
  have lim : Tendsto (fun i => profile (g (x i))) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun k => tendsto_nhds_of_eventually_eq ?_
    exact (eventually_ge_atTop (m k)).mono (fun i hi => hm k (x i) (ex i (m k) hi))
  exact mem_closure_of_tendsto lim (Eventually.of_forall fun i => ⟨_,map _ (hx i),rfl⟩)

theorem child_exceptional {z y : Point} (h : Switch z) (b : Bool)
    (hy : ImageAt z (fun p => child p b) y) : Exceptional y := by
  refine ⟨image_side hy (side_at h b) ?_,image_side hy (side_at h (!b)) ?_⟩
  · exact fun _ force => (force.2 _).mpr rfl
  · exact fun _ force bad => (by decide : ∀ i : Bool, i ≠ (!i)) b ((force.2 b).mp bad)

theorem two_children {z : Point} (sw : Switch z) :
    ∃ y₀ y₁ : Point, y₀ ≠ y₁ ∧ Exceptional y₀ ∧ Exceptional y₁ ∧
    ImageAt z (fun p => child p false) y₀ ∧ ImageAt z (fun p => child p true) y₁ := by
  obtain ⟨u,hu,_⟩ := image_for sw (fun p => child p false) (LiveFork.change [false])
  obtain ⟨v,hv,_⟩ := image_for sw (fun p => child p true) (LiveFork.change [true])
  refine ⟨u,v,?_,child_exceptional sw _ hu,child_exceptional sw _ hv,hu,hv⟩
  intro eq
  subst v
  obtain ⟨k,sep⟩ := Checker.bit_level
  obtain ⟨i,hi⟩ := hu k
  obtain ⟨j,hj⟩ := hv k
  obtain ⟨p,_,e⟩ := realize sw.1 (max i j)
  have same := (hi p (e i (le_max_left _ _))).trans (hj p (e j (le_max_right _ _))).symm
  exact Bool.false_ne_true (sep k le_rfl p p false true ((entry_eq k _ _).mp same))
end Branches
