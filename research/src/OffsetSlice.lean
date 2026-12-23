import OffsetRisk

/-! Prescribed visible coordinates need not be Boolean. A fixed
interior value can be represented by 1/2 for evaluating faces.
No continuous map here varies the fixed slice parameter. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}

structure Pins where
  pinned : ℕ → Prop
  target : Space

variable {P : Pins}
def obey (P : Pins) (p : Space) := ∀ i, P.pinned i → p i=P.target i
def slice (φ : CNF) (P : Pins) := {p | p∈cube φ ∧ obey P p}
def fixes (P : Pins) (r : Space) := ∀ i, P.pinned i → r i=0
def tri (a : ℝ) : ℝ := if a=0 then 0 else if a=1 then 1 else 1/2
def sample (P : Pins) (p : Space) : Space := fun i =>
  if P.pinned i then tri (P.target i) else p i
def round (P : Pins) (p : Space) : Space := fun i =>
  if P.pinned i then P.target i else snap p i
def supported (φ : CNF) (p : Space) := ∀ i, Chambers.width φ≤ i → p i=0

theorem good (h : ∀ i, 0≤r i) (k : fixes P r) (φ : CNF) : Good (slice φ P) r :=
  ⟨h,fun _ t => t.1.1,fun _ t _ u v =>
    ⟨face t.1 u v.1,fun i a => (v.2 i (k i a)).trans (t.2 i a)⟩⟩
theorem c_sample (P : Pins) : Continuous (sample P) := by
  apply continuous_pi;intro i;unfold sample
  split
  · exact continuous_const
  exact continuous_apply _
theorem c_round (P : Pins) : Continuous (round P) := by
  apply continuous_pi;intro i;unfold round snap move
  split
  · exact continuous_const
  exact Flags.clip.comp (((continuous_apply i).sub continuous_const).div_const _)

theorem kept (h : obey P p) : sameFace p (sample P p) ∧ sameFace p (round P p) := by
  constructor
  · intro i;rw [sample]
    split
    · rename_i b;rw [←h i b];constructor <;> intro u <;> simp [u,tri]
    exact ⟨id,id⟩
  intro i;rw [round]
  split
  · rename_i b;rw [←h i b];exact ⟨id,id⟩
  exact snap_face _ _

theorem tri_face (a : ℝ) :
    (move (1/4) (tri a)=0 → a=0) ∧ (move (1/4) (tri a)=1 → a=1) := by
  by_cases k : a=0
  · subst a;norm_num [tri,move,clamp]
  by_cases t : a=1
  · subst a;norm_num [tri,move,clamp]
  norm_num [tri,k,t,move,clamp]
theorem restored (P : Pins) (p : Space) : sameFace (snap (sample P p)) (round P p) := by
  intro i
  unfold round snap sample
  split
  · exact tri_face _
  exact ⟨id,id⟩

theorem small (P : Pins) (u : unit p) : unit (sample P p) := by
  intro i;rw [sample];split
  · unfold tri;split_ifs <;> norm_num
  exact u i
theorem rounded (u : unit p) (h : obey P p) : unit (round P p) := by
  intro i;rw [round];split
  · rename_i b;rw [←h i b];exact u _
  exact Flags.bounded _
theorem maintains (P : Pins) (p : Space) : obey P (round P p) :=
  fun _ t => ite_eq_left t
theorem to_vertex (h : p∈slice φ P) : round P p∈slice φ P :=
  ⟨face h.1 (rounded h.1.1 h.2) (kept h.2).2,maintains _ _⟩

def score (φ : CNF) (P : Pins) (p : Space) := risk (sample P p) φ
theorem zero (t : p∈slice φ P) : score φ P p≤0 :=
  none (face t.1 (small _ t.1.1) (kept t.2).1)
theorem valid (u : unit p) (d : supported φ p) (h : obey P p) (e : score φ P p≤1/4) :
    round P p∈slice φ P := by
  refine ⟨⟨rounded u h,fun a c => ⟨?_,confident e ?_⟩⟩,maintains _ _⟩
  · intro i l;exact (c i).1 (((kept h).2 i).1 (d i l))
  exact fun i => ⟨fun x => (c i).1 ((restored _ _ i).1 x),
    fun x => (c i).2 ((restored _ _ i).2 x)⟩
theorem within (h : p∈slice φ P) (t : I) : line p (round P p) t∈slice φ P := by
  have a := to_vertex h
  obtain ⟨u,v⟩ := along h.1.1 a.1.1 t
  refine ⟨face h.1 u (fun i => ⟨fun k => ?_,fun k => ?_⟩),
    fun i k => (v i ((h.2 i k).trans (a.2 i k).symm)).trans (h.2 i k)⟩
  · exact (v i (k.trans (((kept h.2).2 i).1 k).symm)).trans k
  exact (v i (k.trans (((kept h.2).2 i).2 k).symm)).trans k
end
end KnotRoundTrip.Next.Offset
