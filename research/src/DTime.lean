import DGuard
import DSeam

/-! Stronger physical obstruction. Count short transcripts rather
than picking one lucky input, so the time bound applies to almost all
diagonal inputs if there is no genuine signal off the diagonal. -/
namespace KnotRoundTrip.Next.Inside
open Complexity BarrierRoundTrip
open PNP.ClockBridge
open Thread (Built)
open Register (Gate)
open Plain (sound)
open Tape (accepts realizes)
open scoped Classical
noncomputable section
variable {k d : ℕ} {M : OneHead} {g : W → W} {D : Gate}

abbrev Index (M : OneHead) (k d : ℕ) := Fin (cuts k) × (Fin d → Option (Fin M.states))
def amount (M : OneHead) (k d : ℕ) := cuts k*(M.states+1)^d

theorem card (M : OneHead) (k d : ℕ) :
    Fintype.card (Index M k d)=amount M k d := by simp [Index,amount]

def path (M : OneHead) (u : Data k) (t : ℕ) (i : Fin (cuts k)) :=
  Tape.trail M (seam k i) t (M.start (query u u))
def short (M : OneHead) (d : ℕ) (u : Data k) :=
  ∃ t i, accepts M (M.start (query u u)) t ∧ (path M u t i).length≤d
def easy (M : OneHead) (k d : ℕ) :=
  Finset.univ.filter (fun u : Data k => short M d u)
def signal (g : W → W) (D : Gate) (k : ℕ) := ∃ u v : Data k, trace g D u v

theorem few (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (impl : realizes M D) (no : ¬signal g D k) (d : ℕ) :
    (easy M k d).card ≤ amount M k d := by
  let E := easy M k d
  have h (u : ↥E) : short M d u.val := (Finset.mem_filter.mp u.property).2
  choose time idx data using h
  let key (u : ↥E) : Index M k d :=
    (idx u,Tape.code M d (path M u.val (time u) (idx u)))
  have inj : Function.Injective key := by
    intro u v e
    have left : idx u=idx v := congrArg Prod.fst e
    have right : Tape.code M d (path M u.val (time u) (idx u))=
        Tape.code M d (path M v.val (time v) (idx v)) := congrArg Prod.snd e
    have raw := Tape.separate M (data u).2 (data v).2 right
    rw [←left] at raw
    obtain ⟨m,yes⟩ := Tape.splice (paste M u.val v.val (idx u))
      (data u).1 (data v).1 raw
    obtain ⟨r,ok⟩ := impl (source u.val v.val) (Guard.start (source u.val v.val))
    have j := Tape.consistent ok yes
    apply Subtype.ext
    by_contra ne
    exact no ⟨_,_,hit b s ne j⟩
  have n := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,card] at n
  exact n

def slow (M : OneHead) (d : ℕ) (u : Data k) :=
  (∃ t, accepts M (M.start (query u u)) t) ∧
    ∀ t, accepts M (M.start (query u u)) t →
      (∀ i, d<(path M u t i).length) ∧
      cuts k*(d+1)≤t ∧ total k*(d+1)≤107*t

theorem costly (pos : 0<k) (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (impl : realizes M D) (u : Data k) (m : u∉easy M k d) : slow M d u := by
  obtain ⟨t,ok⟩ := impl (source u u) (Guard.start (source u u))
  rw [Tape.done,refuse b s] at ok
  refine ⟨⟨t,ok⟩,fun t h => ?_⟩
  have high (i) : d<(path M u t i).length := lt_of_not_ge fun v =>
    m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,i,h,v⟩)
  have l := Tape.at_least M (M.start (query u u)) (seam k) (range k) t d high
  have f : total k ≤ 107*cuts k := by have := maximum k pos;unfold cuts;omega
  refine ⟨high,l,(Nat.mul_le_mul_right _ f).trans ?_⟩
  rw [mul_assoc];exact Nat.mul_le_mul_left _ l

theorem physical (pos : 0<k) (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (impl : realizes M D) (d : ℕ) :
    signal g D k ∨
      ((easy M k d).card≤amount M k d ∧
        (∀ u : Data k, u∉easy M k d → slow M d u) ∧
        2^(k^3) ≤ (Finset.univ.filter (fun u : Data k => slow M d u)).card + amount M k d) := by
  apply or_iff_not_imp_left.mpr
  intro no
  have a := few b s impl no d
  have c := fun u : Data k => costly (d:=d) pos b s impl u
  refine ⟨a,c,?_⟩
  have sub : (Finset.univ : Finset (Data k))⊆
      Finset.univ.filter (fun u : Data k => slow M d u) ∪ easy M k d := by
    intro u h
    by_cases t : u∈easy M k d
    · exact Finset.mem_union.mpr (.inr t)
    exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨h,c u t⟩))
  have l := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,population] at l
  exact l.trans (Nat.add_le_add_left a _)

end
end KnotRoundTrip.Next.Inside
