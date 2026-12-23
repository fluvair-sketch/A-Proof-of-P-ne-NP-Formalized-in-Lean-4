import FenceCone

/-! The Euler characteristic of the finite clique complex, with
the degree sign 1-|face| reduced modulo 2. Equivalently use one
minus the alternating sum including the empty face. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {m i j k : ℕ} {u v : Data} {G : Graph}

abbrev Cell := Finset ℕ
def clique (G : Graph) (s : Cell) :=
  ∀ i∈s, ∀ j∈s, G.exclude i j=false
def faces (G : Graph) := (range G.size).powerset.filter (clique G)
def sign (s : Cell) := (-1:ℤ)^s.card
def sum (s : Finset Cell) := ∑ a∈s,sign a
def chi (G : Graph) := 1-sum (faces G)
def allowed (m : ℕ) (s : Cell) :=
  (∀ i∈s, 0 < i ∧ i≤4*m) ∧
  ∀ i∈s, ∀ j∈s, i≠j → group i=group j → tip i ∧ tip j
def ordinary (m : ℕ) := (range (4*m+1)).powerset.filter (allowed m)
variable {s a b : Cell}
theorem member : s∈ordinary m ↔ allowed m s := by
  rw [ordinary,mem_filter,mem_powerset]
  exact and_iff_right_of_imp fun t i h => mem_range.mpr (Nat.lt_succ_of_le (t.1 i h).2)

theorem in_clique : s∈faces G ↔ (∀ i∈s, i<G.size) ∧ clique G s := by
  rw [faces,mem_filter,mem_powerset]
  simp only [Finset.subset_iff,mem_range]

theorem character (e : same m u v) (a : 0 < i) (l : i≤4*m) (b : 0<j) (r : j≤4*m)
    (h : i≠j) (t : group i=group j) :
    (bar u v i j=false ∧ bar u v j i=false) ↔ tip i∧tip j := by
  have w := e (group i) (by unfold group;omega)
  have s := e (group j) (by unfold group;omega)
  by_cases p : tip i <;> by_cases q : tip j <;>
    simp [bar,remote,h,h.symm,t,p,q,w,s]

theorem diagonal (e : same m u v) : faces (graph m u v)=insert {0} (ordinary m) := by
  ext s
  rw [in_clique,mem_insert,member]
  constructor
  · rintro ⟨l,h⟩
    by_cases p : 0∈s
    · left
      have j : ∀ i∈s, i=0 := by
        intro i m
        by_contra t
        rcases blocked e i (l _ m) t with r|r
        · exact Bool.false_ne_true ((h _ p _ m).symm.trans r)
        exact Bool.false_ne_true ((h _ m _ p).symm.trans r)
      ext i;rw [mem_singleton];exact ⟨j _,fun y => y.symm ▸ p⟩
    right
    have k (i) (v : i∈s) : 0 < i ∧ i≤4*m :=
      ⟨Nat.pos_of_ne_zero (fun y => p (y ▸ v)),Nat.le_of_lt_succ (l _ v)⟩
    exact ⟨k,fun i a j b r t =>
      (character e (k i a).1 (k i a).2 (k j b).1 (k j b).2 r t).mp ⟨h _ a _ b,h _ b _ a⟩⟩
  rintro (rfl|h)
  · exact ⟨fun i l => (mem_singleton.mp l).symm ▸ (graph m u v).pos,
      fun i l j r => by rw [mem_singleton.mp l,mem_singleton.mp r,Graph.loop]⟩
  refine ⟨fun i p => Nat.lt_succ_of_le (h.1 i p).2,fun i a j b => ?_⟩
  change bar u v i j=false
  by_cases q : i=j
  · simp [bar,q]
  by_cases t : group i=group j
  · exact ((character e (h.1 _ a).1 (h.1 _ a).2 (h.1 _ b).1 (h.1 _ b).2 q t).mpr
      (h.2 _ a _ b q t)).1
  have p : remote i j := ⟨(h.1 _ a).1.ne',(h.1 _ b).1.ne',t⟩
  simp [bar,p]

theorem signed (q : Disjoint a b) : sign (a∪b)=sign a*sign b := by
  rw [sign,card_union_of_disjoint q,pow_add];rfl

end
end KnotRoundTrip.Next.Fence
