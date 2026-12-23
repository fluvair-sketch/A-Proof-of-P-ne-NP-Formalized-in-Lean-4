import TallyLayout

/-! Canonical tapes for both the query and the input being built.
Appending moves to the next blank. All cells following it are blank. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section

def pos (w : W) (i : ℕ) : Tape := { Tape.init (w.map Γ.ofBool) with head:=i }
def tip (w : W) := pos w (w.length+1)
def ones (n : ℕ) := List.replicate n true

theorem raw (w : W) (i) : (pos w i).StartInvariant :=
  Tape.StartInvariant.init_ofBool w

theorem ne_start (w : W) (i) : (pos w (i+1)).read≠Γ.start :=
  (raw w _).read_ne_start (Nat.succ_pos i)

theorem blank (w : W) : (tip w).read=Γ.blank :=
  Tape.init_ofBool_cells_ge _ _ le_rfl
theorem vacant (w : W) : apply (tip w) idle=tip w := by
  have p := move (raw w (w.length+1)) .stay (fun h => (ne_start w _ h).elim)
  rw [show (pos w (w.length+1)).read=Γ.blank from blank w] at p
  exact p

theorem retreat_tip (w : W) :
    apply (tip w) (preserve (tip w).read .left)=pos w w.length :=
  move (raw w _) _ (fun h => (ne_start w _ h).elim)

theorem append_bit (u : W) (b : Bool) :
    apply (tip u) (.ofBool b,.right)=tip (u++[b]) := by
  rw [force (fun _ => rfl),Γw.ofBool_toΓ]
  apply Tape.ext
  · change ((tip u).write (Γ.ofBool b)).head+1=(u++[b]).length+1
    rw [Tape.write_head,List.length_append]
    rfl
  rw [Tape.writeAndMove,Tape.move_cells,Tape.write,
    ite_eq_right (show (tip u).head≠0 from Nat.succ_ne_zero _)]
  change Function.update (Tape.init (u.map Γ.ofBool)).cells (u.length+1) (Γ.ofBool b)=
    (Tape.init ((u++[b]).map Γ.ofBool)).cells
  funext i
  cases i with
  | zero => rw [Function.update_of_ne (by omega),Tape.init_cells_zero,Tape.init_cells_zero]
  | succ j =>
    rcases Nat.lt_trichotomy j u.length with l|e|g
    · rw [Function.update_of_ne (by omega),Tape.init_ofBool_cells_lt _ _ l,
        Tape.init_ofBool_cells_lt _ _ (by simp;omega),List.getElem_append_left l]
    · subst j
      rw [Function.update_self,Tape.init_ofBool_cells_lt _ _ (by simp),
        List.getElem_append_right le_rfl]
      simp
    rw [Function.update_of_ne (by omega),Tape.init_ofBool_cells_ge _ _ g.le,
      Tape.init_ofBool_cells_ge _ _ (by simp;omega)]

theorem next_one (n : ℕ) : apply (tip (ones n)) (.one,.right)=tip (ones (n+1)) := by
  have h := append_bit (ones n) true
  rw [ones,←List.replicate_succ'] at h;exact h

theorem query (u : W) : (tip u).oracleQuery=u := by
  apply List.ext_getElem (by rw [Tape.length_oracleQuery];rfl)
  intro i h k
  simp only [Tape.oracleQuery,List.getElem_ofFn,tip,pos,Tape.init_ofBool_cells_lt u i k]
  cases u[i] <;> rfl

theorem tip_nil : tip []=bank := rfl
theorem top_at (u : W) : pos u 0=Tape.init (u.map Γ.ofBool) := rfl
theorem next_at (u : W) : pos u 1=(Tape.init (u.map Γ.ofBool)).move .right := rfl

end
end KnotRoundTrip.Next.Tally
