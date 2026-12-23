import LateBoard

/-! A common positive candidate for each possible continuation.
Its canonical address is available from n, the number of blocks
and the vector, independently of the as yet unseen printing. -/
namespace KnotRoundTrip.Next.Late
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Fan (Block)
open Thread (candidate best)
open scoped Classical
noncomputable section
variable {n k : ℕ} {v : Block n} {p : Sheet n k}

def rest (n k : ℕ) := bytes n k+1-n
def assignment (k : ℕ) (v : Block n) := Fan.fill v (rest n k)
def addr (k : ℕ) (v : Block n) := Fan.column v (rest n k)
def fits (p : Sheet n k) (v : Block n) := ∀ j w, p j=some w → w=v

theorem cap (n k : ℕ) : bytes n k+1=n+rest n k := by
  unfold rest;have := room n k;omega

theorem issued (p : Sheet n k) (v : Block n) :
    addr k v=Shape.encode (Shores.span (board p)) (assignment k v) := by
  rw [addr,Fan.column,←cap,Shores.span,length,show 2*(bytes n k+1)+4=2*bytes n k+6 by omega];rfl

theorem injective (k : ℕ) : Function.Injective (@addr n k) := by
  intro v u e
  have t := congrArg Shores.payload e
  rw [addr,addr,Fan.column,Fan.column,Shape.decoded,Shape.decoded] at t
  funext i
  exact (Fan.read_fill v (rest n k) i).symm.trans
    ((congrArg (fun z => Assignment.get z i.val) t).trans (Fan.read_fill _ _ i))

theorem correct (h : fits p v) :
    ThreeSAT.Witness (board p) (assignment k v) := by
  refine ⟨⟨form p,rfl,?_,(valid _ _).mpr ?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (typed p)⟩
  · rw [length,assignment,Fan.len_fill,←cap]
  refine ⟨Fan.tail_fill _ _ _ le_rfl (by rw [←cap];exact Nat.lt_succ_of_le (room _ _).le),?_⟩
  intro j w e i
  rw [h j w e];exact Fan.read_fill v _ i

theorem offered (h : fits p v) :
    candidate (board p) (addr k v) ∧ Sign.normal (board p) (addr k v) ∧
    addr k v≠Register.origin (board p) ∧ ThreeSAT.Witness (board p) (Shores.payload (addr k v)) := by
  have a := correct h
  have e : candidate (board p) (addr k v) := by rw [issued p];exact Shape.accepted a
  refine ⟨e,⟨e,Or.inr ?_⟩,?_,?_⟩
  · rw [e.1,issued p,Shape.decoded]
  · intro t
    have z : Shores.side (addr k v)=true := rfl
    rw [t,Register.origin,Shores.repeated_side] at z;contradiction
  rw [issued p,Shape.decoded];exact a

theorem highest (h : fits p v) (full : v=top n ∨ ∃ j, p j=some v) :
    best (board p) (addr k v) := by
  have ok := correct h
  refine Fan.largest (s:=rest n k) (a:=v) (by rw [length,cap]) ok ?_
  rintro w ⟨⟨φ,e,_,t⟩,_⟩
  have u : form p=φ := CNF.encode_injective e
  subst φ
  obtain ⟨mark,agrees⟩ := (valid _ _).mp t
  have le : n≤w.length := by
    by_contra! lt
    rw [Assignment.get_of_length_le lt.le] at mark;contradiction
  refine .inl ⟨le,fun i _ bit => ?_⟩
  rcases full with rfl|⟨j,m⟩
  · rfl
  exact (agrees j _ m i).symm.trans bit

theorem free (v : Block n) (k : ℕ) : fits (blank n k) v := by
  intro j w e;contradiction

theorem all_free (n k : ℕ) : best (board (blank n k)) (addr k (top n)) :=
  highest (free _ _) (.inl rfl)

theorem locked (j : Fin k) (v : Block n) : best (board (atOne j v)) (addr k v) := by
  refine highest ?_ (.inr ⟨j,by simp [atOne]⟩)
  intro i w e
  unfold atOne at e
  split at e
  · exact (Option.some.inj e).symm
  contradiction

end
end KnotRoundTrip.Next.Late
