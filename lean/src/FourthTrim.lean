import FourthFreeze

/-! Once one control is down, reset every unobserved block to the same two-phase pattern. No other data variables are consulted. A solution realizing any three pins differs from one of four fixed backgrounds in at most thirty positions. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {S : SetOfPins}
def blank (c d : Bool) (i : ℕ) := if (i-6)%5=1 then c else if (i-6)%5=2 then d else false
def idle (a : TotalAssignment) := blank (a 0 && a 1) (a 0 && a 1 && a 2)
def reduce (z : W) (S : SetOfPins) (a : TotalAssignment) (i : ℕ) :=
  if i∈region z S then a i else idle a i
theorem keep {i : ℕ} (h : i∈region z S) : reduce z S a i=a i := ite_eq_left h
theorem start (z : W) (S : SetOfPins) (a : TotalAssignment) (r : i<6) :
    reduce z S a i=a i := keep (Finset.mem_union.mpr (.inl (Finset.mem_range.mpr r)))
theorem local_wire (z : W) (S : SetOfPins) (g : i<4) :
    wire j i∈region z S ↔ j∈markedRows S := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with b|b
    · rw [Finset.mem_range] at b;unfold wire at b;omega
    obtain ⟨k,p,q⟩ := Finset.mem_biUnion.mp b
    rcases Finset.mem_union.mp q with u|u
    · obtain ⟨r,_,t⟩ := Finset.mem_image.mp u
      have : k=j := by unfold position wire at t;omega
      rwa [←this]
    obtain ⟨r,_,t⟩ := Finset.mem_image.mp u
    unfold datum wire at t
    omega
  intro b
  exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j,b,Finset.mem_union.mpr
    (.inl (Finset.mem_image.mpr ⟨⟨i+1,by omega⟩,Finset.mem_univ _,rfl⟩))⟩))

theorem active (h : j∈markedRows S) (p : valid a z j) : valid (reduce z S a) z j := by
  have w (r) (v : r<4) : reduce z S a (wire j r)=a (wire j r) :=
    keep ((local_wire z S v).mpr h)
  have f (i : Fin 3) : hit (reduce z S a) z j i ↔ hit a z j i := by
    unfold hit
    have e : datum (letter z j i).var∈region z S :=
      Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j,h,Finset.mem_union.mpr
        (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩))
    rw [keep e]
  simp only [valid,f,w 0 (by decide),w 1 (by decide),w 2 (by decide),w 3 (by decide),
    start z S a (show 0<6 by decide),start z S a (show 1<6 by decide),
    start z S a (show 2<6 by decide),start z S a (show 3<6 by decide)]
  exact p

theorem waiting (t : ¬high a) (h : j∉markedRows S) : valid (reduce z S a) z j := by
  have w (r) (v : r<4) : reduce z S a (wire j r)=
      (if r+1=1 then a 0 && a 1 else if r+1=2 then a 0 && a 1 && a 2 else false) := by
    have u : (wire j r-6)%5=r+1 := by unfold wire;omega
    rw [reduce,ite_eq_right (mt (local_wire z S v).mp h),idle,blank,u]
  simp only [valid,w 0 (by decide),w 1 (by decide),w 2 (by decide),w 3 (by decide),
    start z S a (show 0<6 by decide),start z S a (show 1<6 by decide),
    start z S a (show 2<6 by decide),start z S a (show 3<6 by decide)]
  simp only [high] at t
  norm_num
  grind
theorem legal (h : ok z a) (S : SetOfPins) (v : ¬high a) : ok z (reduce z S a) := by
  constructor
  · simp only [key,start z S a (show 2<6 by decide),start z S a (show 4<6 by decide),
      start z S a (show 5<6 by decide)]
    exact h.1
  intro j l
  by_cases t : j∈markedRows S
  · exact active t (h.2 _ l)
  exact waiting v t

theorem few (d : S.card≤3) (h : ok z a) :
    ∃ b c f, ok z b ∧ ¬high b ∧ (∀ i∈S, b i=a i) ∧
      ∀ i, i∉region z S → b i=blank c f i := by
  let r := lower S a
  refine ⟨reduce z S r,r 0 && r 1,r 0 && r 1 && r 2,legal (switch h S) S (slack a d),?_,
    fun i e => (keep (covered z e)).trans (held a e),fun _ t => ite_eq_right t⟩
  simpa only [high,start z S r (show 0<6 by decide),start z S r (show 1<6 by decide),
    start z S r (show 2<6 by decide),start z S r (show 3<6 by decide)] using
    (show ¬high r from slack a d)

end
end KnotRoundTrip.Next.Fourth
