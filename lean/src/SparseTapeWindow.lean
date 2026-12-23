import SparseBundle

/-! Bounded windows of genuine library tapes. One bit plane per
symbol, and an integer head index. A move updates every plane in
ordinary FP. Only the read operations require an in-range head. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def color (d : ℕ) (t : Tape) (b : Γ) := word d (fun i => t.cells i=b)
def block (d : ℕ) (t : Tape) := pair (rule t.head) (bundle (color d t))

variable {X : Type} {e : X → W} {d : X → ℕ} {t : X → Tape}
def coded (e : X → W) (d : X → ℕ) (t : X → Tape) :=
  emits e (fun x => block (d x) (t x))

theorem head (u : coded e d t) : counts e (fun x => (t x).head) :=
  from_rule (emits.left u)
theorem plane (u : coded e d t) (b : Γ) :
    emits e (fun x => color (d x) (t x) b) := part (emits.right u) b
theorem scan (u : coded e d t) {j : X → ℕ} (p : counts e j) (b : Γ)
    (l : ∀ x, j x < d x) : reads e (fun x => (t x).cells (j x)=b) :=
  (bit (plane u b) p).iff (fun x => word_at (l x))
theorem peek (u : coded e d t) (b : Γ) (l : ∀ x, (t x).head < d x) :
    reads e (fun x => (t x).read=b) := scan u (head u) b l

theorem moved (u : coded e d t) (a : Dir3) :
    coded e d (fun x => (t x).move a) := by
  have r : counts e (fun x => ((t x).move a).head) := by
    cases a
    · exact (head u).sub (counts.const e 1)
    · exact (head u).add (counts.const e 1)
    exact head u
  apply r.emit.pair
  apply pack
  intro b
  exact (plane u b).of_eq fun x => by simp [color,Tape.move_cells]

def fresh (c b : Γ) (t : Tape) (i : ℕ) :=
  (0<t.head ∧ i=t.head ∧ c=b) ∨
    ((t.head=0 ∨ i≠t.head) ∧ t.cells i=b)

theorem fresh_ok (c b : Γ) (v : Tape) (i : ℕ) :
    fresh c b v i ↔ (v.write c).cells i=b := by
  by_cases p : v.head=0
  · simp [fresh,Tape.write,p]
  have r := Nat.pos_of_ne_zero p
  by_cases f : i=v.head
  · subst i;simp [fresh,Tape.write,r,p]
  rw [Tape.write,ite_eq_right p]
  change fresh c b v i ↔ Function.update v.cells v.head c i=b
  rw [Function.update_of_ne f]
  simp [fresh,f,p]

theorem changed (u : coded e d t) (h : counts e d) (c : Γ) :
    coded e d (fun x => (t x).write c) := by
  have r : counts e (fun x => ((t x).write c).head) := by
    simp only [Tape.write_head];exact head u
  apply r.emit.pair
  apply pack
  intro b
  let p := fun x i => (0<(t x).head ∧ i=(t x).head ∧ c=b) ∨
    (((t x).head=0 ∨ i≠(t x).head) ∧ Assignment.get (color (d x) (t x) b) i=true)
  have r0 := counts.const (ext e) 0
  have m := (head u).up
  have q := (idx e).equal m
  have f : reads (ext e) (fun y => p y.1 y.2) :=
    ((r0.lt m).both (q.both (reads.triv _ (c=b)))).either
      (((m.equal r0).either q.neg).both (bit (plane u b).up (idx _)))
  refine (writes (p:=p) h f).of_eq fun x => ?_
  unfold color word
  apply List.map_congr_left
  intro i l
  apply decide_eq_decide.mpr
  have a : (Assignment.get (color (d x) (t x) b) i=true ↔ (t x).cells i=b) :=
    word_at (List.mem_range.mp l)
  simp only [p,a]
  exact fresh_ok _ _ _ _

theorem issued (u : coded e d t) (h : counts e d) (c : Γw) (a : Dir3) :
    coded e d (fun x => (t x).writeAndMove c.toΓ a) := moved (changed u h _) _

theorem block_size (m : ℕ) (v : Tape) (p : v.head≤m) :
    (block m v).length≤(Fintype.card Γ+1)*(2*m+2) := by
  have t : ∀ b, (color m v b).length≤m := by intro b;simp [color,word]
  have l := bundle_width t
  rw [block,pair_length,rule,List.length_replicate,Nat.add_mul (Fintype.card Γ) 1,Nat.one_mul]
  omega

end
end KnotRoundTrip.Next.Sparse
