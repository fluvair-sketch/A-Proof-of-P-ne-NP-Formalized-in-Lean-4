import FourthCover

/-! The physical threshold is a run of nine ones followed by zeros. It is public before any search. The first bit selects the positive side, and a doubled pair 11 is read for each of the four controls. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Shores (payload side)
open Thread (candidate)
def ones (n : ℕ) := List.replicate n true
def target (w : W) := w.take 9 = ones 9
theorem lowest (w : W) : List.replicate w.length false≤w := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih =>
    rw [List.length_cons,List.replicate_succ]
    cases b
    · exact List.cons_le_cons false ih
    exact (show false :: List.replicate w.length false < true :: w from List.Lex.rel (by decide)).le
theorem cutoff {m n : ℕ} (t : w.length=n+m) :
    ones n++List.replicate m false≤w ↔ w.take n = ones n := by
  induction n generalizing w with
  | zero =>
    rw [Nat.zero_add] at t
    exact iff_of_true (by rw [←t];exact lowest w) rfl
  | succ n ih =>
    cases w with
    | nil => simp only [List.length_nil] at t;omega
    | cons b w =>
      have c : w.length=n+m := by simp only [List.length_cons] at t;omega
      have d : ones (n+1)=true::ones n := List.replicate_succ
      rw [d,List.cons_append,List.take_succ_cons,List.cons.injEq]
      cases b
      · exact iff_of_false (not_le.mpr (show false::w < true::(ones n++List.replicate m false)
          from List.Lex.rel (by decide))) (fun h => Bool.false_ne_true h.1)
      rw [and_iff_right rfl,←ih c]
      exact ⟨fun g => le_of_not_gt fun t => not_lt_of_ge g (List.Lex.cons t),
        List.cons_le_cons true⟩

theorem carries (t : target w) : high (Assignment.get (payload w)) := by
  have e : w = ones 9++w.drop 9 := by rw [←(show w.take 9 = ones 9 from t),List.take_append_drop]
  rw [e]
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem start_four (t : high (Assignment.get w)) :
    ∃ q : W, w=true::true::true::true::q := by
  rcases w with _|⟨a,w⟩
  · exact (Bool.false_ne_true t.1).elim
  rcases w with _|⟨b,w⟩
  · exact (Bool.false_ne_true t.2.1).elim
  rcases w with _|⟨c,w⟩
  · exact (Bool.false_ne_true t.2.2.1).elim
  rcases w with _|⟨d,w⟩
  · exact (Bool.false_ne_true t.2.2.2).elim
  obtain ⟨ha,hb,hc,hd⟩ := t
  change a=true at ha
  change b=true at hb
  change c=true at hc
  change d=true at hd
  exact ⟨w,by rw [ha,hb,hc,hd]⟩
theorem leading {w : W} (t : high (Assignment.get w)) (r : W) :
    target (true::pair w r) := by
  obtain ⟨u,rfl⟩ := start_four t
  rfl
theorem exits (g : candidate (text z) w) (d : target w) : Tandem.test z := by
  have e : side w=true := by
    have v : w = ones 9++w.drop 9 := by rw [←(show w.take 9 = ones 9 from d),List.take_append_drop]
    rw [v];rfl
  rcases g.2 with g|⟨_,g⟩
  · rw [g,Shores.repeated_side] at e;contradiction
  exact hard (decode g) (carries d)
theorem enters (h : Tandem.test z) :
    ∃ w, candidate (text z) w ∧ target w := by
  obtain ⟨a,r,d⟩ := (four z).mpr h
  let v := Scope.save (text z) a
  have ok := (full z a).mpr r
  have le : v.length≤(text z).length+1 := ThreeSAT.witness_length_le _ _ ok
  let pad := List.replicate (Shores.span (text z)-(2*v.length+3)) false
  have b : 4≤(text z).length+1 := by
    have t : 3<(board z).encode.length+1 := by
      rw [board,CNF.encode_append,List.length_append]
      have r : 4≤head.encode.length := by decide
      omega
    exact t
  have g : high (Assignment.get v) := by
    exact ⟨(Scope.stored _ a (show 0<(text z).length+1 by omega)).trans d.1,
      (Scope.stored _ a (show 1<(text z).length+1 by omega)).trans d.2.1,
      (Scope.stored _ a (show 2<(text z).length+1 by omega)).trans d.2.2.1,
      (Scope.stored _ a (show 3<(text z).length+1 by omega)).trans d.2.2.2⟩
  refine ⟨_,⟨?_,.inr ⟨rfl,?_⟩⟩,leading g pad⟩
  · rw [List.length_cons,pair_length,show pad.length=_ from List.length_replicate]
    unfold Shores.span;omega
  simpa only [Thread.verifies,payload,List.drop_succ_cons,List.drop_zero,pairFst_pair] using ok

end
end KnotRoundTrip.Next.Fourth
