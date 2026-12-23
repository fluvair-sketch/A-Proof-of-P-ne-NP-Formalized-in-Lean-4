import GPress

/-! Tight endpoint: losing only the highest rational degree on this
one always-positive family suffices. Requiring public refusal of the
all-zero fallback changes the raw threshold from three to five. -/
namespace KnotRoundTrip.Next.Guard
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built marks ports allowed)
open Plain (sound price)
open Register (origin)
open Stars (W)
open Jones.Laurent.Batch (one)
open scoped Classical
noncomputable section
variable {g : W → W} {d : Register.Gate}

def extra (d : Register.Gate) : Register.Gate := fun x a => d x a || Thread.standard x a
theorem public_extra (p : Public d) : Public (extra d) :=
  (p.or Thread.cheap).of_iff fun _ => Bool.or_eq_true_iff.symm
theorem root (d : Register.Gate) (x : W) : extra d x (origin x)=true :=
  Bool.or_eq_true_iff.mpr (.inr (decide_eq_true rfl))

theorem correct {x y : W} (b : Built x y) (ok : Plain.matching x y (d x))
    (yes : x∈Shores.SAT3) :
    price x y (extra d x)=3 ∧ Sign.Drops x (extra d x) := by
  obtain ⟨h,t,_⟩ := Thread.unique b
  have best := (Thread.missing b h).mp t
  have diff : h≠origin x := by
    intro e
    have p := (Thread.answer best).1.mpr yes
    rw [e,origin,Shores.repeated_side] at p;contradiction
  let U := ({h,origin x}:Finset W)
  have sz : U.card=2 := Finset.card_pair diff
  have both : marks x (extra d x)=U := by
    ext a
    rw [marks,Finset.mem_filter,show U={h,origin x} from rfl,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨m,p⟩
      rcases Bool.or_eq_true_iff.mp p with c|e
      · rw [ok _ m] at c
        exact .inl ((Thread.singleton b t a).mp (of_decide_eq_true c))
      exact .inr (of_decide_eq_true e)
    rintro (rfl|rfl)
    · have m := allowed.mpr best.1.1
      exact ⟨m,Bool.or_eq_true_iff.mpr (.inl ((ok _ m).trans (decide_eq_true t)))⟩
    exact ⟨allowed.mpr List.length_replicate,root _ _⟩
  have safe : sound x y (extra d x) := by
    intro a m q
    exact ((Plain.tight b _).mpr ok).1 _ m (Bool.or_eq_false_iff.mp q).1
  have filtered : marks x (Sign.cut x (extra d x))=U := by
    apply Finset.Subset.antisymm
    · rw [← both]
      intro a q
      obtain ⟨l,e⟩ := Finset.mem_filter.mp q
      exact Finset.mem_filter.mpr ⟨l,(Bool.and_eq_true_iff.mp e).1⟩
    intro a u
    rcases Finset.mem_insert.mp u with e|e
    · rw [e];exact Sign.peak b safe best
    rw [Finset.mem_singleton.mp e]
    exact Finset.mem_filter.mpr ⟨allowed.mpr List.length_replicate,
      Bool.and_eq_true_iff.mpr ⟨root _ _,decide_eq_true ⟨Thread.fallback x,.inl rfl⟩⟩⟩
  have cost := Cube.marked_count b safe
  rw [both,sz] at cost
  have eq := Sign.balance x (extra d x)
  rw [filtered,sz,ite_eq_left (show origin x∈U by simp [U])] at eq
  exact ⟨by omega,(Sign.drop _ _).mpr (by omega)⟩

theorem low (fp : g∈FP) (b : ∀ x, Built x (g x)) (eq : P=NP) :
    ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧ (∀ x, d x (origin x)=true) ∧
      ∀ z, price (word z) (g (word z)) (d (word z))=3 ∧ Sign.Drops (word z) (d (word z)) := by
  obtain ⟨p,f,clean⟩ := (Register.criterion fp b).mpr eq
  have old x := (Register.characterization _ _ _).mp (clean x)
  have ok : ∀ x, sound x (g x) (extra p x) := by
    intro x a m q
    exact ((Plain.tight (b x) _).mpr (old x)).1 _ m (Bool.or_eq_false_iff.mp q).1
  exact ⟨_,public_extra f,ok,root p,fun z => correct (b _) (old _)
    ((ThreeSAT.mem_language_iff_witness _).mpr ⟨[],empty _⟩)⟩

def Full (g : W → W) :=
  ∀ d, Public d → (∀ x, sound x (g x) (d x)) →
    ∀ B, ∃ z∈SAT.language, B≤z.length ∧ Sign.total (word z) (d (word z))<0

def Five (g : W → W) :=
  ∀ d, Public d → (∀ x, sound x (g x) (d x)) → (∀ x, d x (origin x)=true) →
    ∀ B, ∃ z∈SAT.language, B≤z.length ∧ 5≤price (word z) (g (word z)) (d (word z))

def Missing (g : W → W) :=
  ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧ ∀ z, Sign.Drops (word z) (d (word z))

theorem endpoint (fp : g∈FP) (b : ∀ x, Built x (g x)) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ Full g) ∧
    (P≠NP ↔ Full g) ∧ (P≠NP ↔ Five g) ∧ (P=NP ↔ Missing g) := by
  have force : P≠NP → Full g := by
    intro ne d p s B
    obtain ⟨z,v,l,h⟩ := miss (one p s) b ne B
    exact ⟨z,v,l,(small (b _) (s _) v (h 0 (Nat.one_pos))).1⟩
  have high : P≠NP → Five g := by
    intro ne d p s o B
    obtain ⟨z,v,l,h⟩ := miss (one p s) b ne B
    exact ⟨z,v,l,five (b _) (s _) v (h 0 (Nat.one_pos)) (o _)⟩
  have disjoint : Full g → ¬ Missing g := by
    rintro h ⟨d,p,s,t⟩
    obtain ⟨z,_,_,n⟩ := h d p s 0
    exact n.ne ((Sign.drop _ _).mp (t z))
  have yes : P=NP → Missing g := by
    intro h
    obtain ⟨d,a,t,_,q⟩ := low fp b h
    exact ⟨d,a,t,fun z => (q z).2⟩
  have main : P≠NP ↔ Full g := ⟨force,fun all eq => disjoint all (yes eq)⟩
  refine ⟨Positive.Lap.r1_strength.trans main,main,⟨high,?_⟩,⟨yes,?_⟩⟩
  · intro h eq
    obtain ⟨d,a,t,z,q⟩ := low fp b eq
    obtain ⟨u,_,_,v⟩ := h d a t z 0
    exact (by decide : ¬(5:ℕ)≤3) (v.trans_eq (q u).1)
  exact fun m => Classical.byContradiction (fun h => disjoint (force h) m)
end
end KnotRoundTrip.Next.Guard
