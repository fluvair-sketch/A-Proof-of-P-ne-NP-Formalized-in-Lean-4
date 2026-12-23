import OwnCubeHull
import OwnCubeBandData

/-! Two arbitrary bit positions of the median of three words are
copied from a single one of the three words. This includes positions
on the same physical bit or beyond the end of a word. -/
namespace CoastlineQ.Own.Cube.Hull
open Complexity Complexity.TM
open KnotRoundTrip.Next
open Majority Band
open scoped Classical
noncomputable section

variable {k n : ℕ} {x y z : Fin n → Bool} {s : Band.Bits} {D : Band.Bits → Prop}

def two (a b c : Prop) := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)

private theorem vote (a b c : Bool) :
    let m := if a=b then a else c
    two (m=a) (m=b) (m=c) := by
  cases a <;> cases b <;> cases c <;> simp [two]

theorem positions (x y z : Fin n → Bool) (s : Band.Bits) (i : ℕ) :
    let u := (text (mid x y z) s)[i]?
    two (u=(text x s)[i]?) (u=(text y s)[i]?) (u=(text z s)[i]?) := by
  dsimp only [text]
  by_cases h : i<n
  · simp only [List.getElem?_append_left (show i<(List.ofFn (mid x y z)).length from
      by simpa using h),List.getElem?_append_left (show i<(List.ofFn x).length from
      by simpa using h),List.getElem?_append_left (show i<(List.ofFn y).length from
      by simpa using h),List.getElem?_append_left (show i<(List.ofFn z).length from by simpa using h),
      List.getElem?_ofFn,h,dite_true]
    simp only [two,Option.some.injEq,mid]
    exact vote _ _ _
  have outside (w : Fin n → Bool) : (List.ofFn w++s)[i]?=s[i-n]? := by
    rw [List.getElem?_append_right (by simp;omega),List.length_ofFn]
  simp only [outside,two,and_self,or_self]

theorem matches_pair (x y z : Fin n → Bool) (s : Band.Bits) (i j : ℕ) :
    let w := text (mid x y z) s
    ∃ t : Fin n → Bool, (t=x ∨ t=y ∨ t=z) ∧ w[i]?=(text t s)[i]? ∧ w[j]?=(text t s)[j]? := by
  have p := positions x y z s i
  have q := positions x y z s j
  intro w
  rcases p with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩ <;> rcases q with ⟨d,e⟩|⟨d,f⟩|⟨e,f⟩ <;>
    first | exact ⟨x,.inl rfl,a,d⟩ | exact ⟨y,.inr (.inl rfl),b,e⟩ | exact ⟨z,.inr (.inr rfl),c,f⟩

theorem median_pattern (l : Lower D n s) (u : Upper D n s)
    (a : x∈group D n s) (b : y∈group D n s) (c : z∈group D n s) :
    Pattern D (text (mid x y z) s) := by
  have size (t : Fin n → Bool) : (text t s).length=n+s.length := by simp [text]
  obtain ⟨left,hleft,al,lo⟩ := l
  obtain ⟨right,hright,ar,hi⟩ := u
  refine ⟨⟨left,hleft.trans (size _).symm,al,lo _⟩,⟨right,hright.trans (size _).symm,ar,hi _⟩,
    fun i j => ?_⟩
  obtain ⟨t,r,copy⟩ := matches_pair x y z s i j
  have h : t∈group D n s := by rcases r with rfl|rfl|rfl <;> assumption
  exact ⟨text t s,(size _).trans (size _).symm,(Finset.mem_filter.mp h).2,copy⟩

def TestAt (A : TM k) (N : ℕ) :=
  ∀ w : Band.Bits, w.length=N →
    (∃ d, Shore.page A d=Cylinder.code A w) ∧
      (Cylinder.code A w∈Shore.Q ↔ Twins.parity w=false)

theorem eventual : ∃ L, ∀ N≥L, TestAt Twins.source N := by
  obtain ⟨L,get⟩ := Twins.realize 0
  refine ⟨L,fun N bound w len => ?_⟩
  obtain ⟨d,_,eq,_,truth,_⟩ := get w (bound.trans_eq len.symm)
  exact ⟨⟨d,eq⟩,by rw [←eq];exact truth⟩

theorem median {A : TM k} {N : ℕ} {v : Band.Bits} (truth : TestAt A N)
    (length : n+s.length=N) (l : Lower (holds A v) n s) (u : Upper (holds A v) n s)
    (a : x∈group (holds A v) n s) (b : y∈group (holds A v) n s)
    (c : z∈group (holds A v) n s) :
    holds A v (text (mid x y z) s) ∧ Twins.parity (List.ofFn (mid x y z))=Twins.parity s := by
  obtain ⟨⟨_,p⟩,h⟩ := truth (text (mid x y z) s) (by simpa [text] using length)
  have good := close A p (median_pattern l u a b c)
  have bit := h.mp (yes A good)
  rw [text,Twins.append] at bit
  exact ⟨good,(by decide : ∀ a b : Bool, Twins.mix a b=false → a=b) _ _ bit⟩

theorem small {A : TM k} {N : ℕ} (truth : TestAt A N) (v : Band.Bits) :
    Small (holds A v) N := by
  intro n s len low high
  by_cases pos : (group (holds A v) n s).Nonempty
  · obtain ⟨x,p⟩ := pos
    exact thin_at _ x (Twins.parity s) (fun _ y _ z => (median truth len low high p y z).2)
  rw [Finset.not_nonempty_iff_eq_empty.mp pos,Finset.card_empty]
  exact Nat.zero_le _

end
end CoastlineQ.Own.Cube.Hull
#print axioms CoastlineQ.Own.Cube.Hull.median
#print axioms CoastlineQ.Own.Cube.Hull.small
