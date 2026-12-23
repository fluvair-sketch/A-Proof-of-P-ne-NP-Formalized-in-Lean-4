import SparseTapeWindow

/-! Initialize genuine tapes and read the precise query prefix,
including the empty word at either head location 0 or 1. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

variable {X : Type} {e f : X → W} {d j : X → ℕ} {t : X → Tape}

theorem front (u : emits e f) (p : counts e j) :
    emits e (fun x => (f x).take (j x)) := by
  obtain ⟨_,a,s⟩ := u;obtain ⟨_,b,r⟩ := p
  exact ⟨_,take_mem_FP a b,fun x => by simp only [s,r]⟩

theorem after (u : emits e f) (p : counts e j) :
    emits e (fun x => (f x).drop (j x)) := by
  obtain ⟨_,a,s⟩ := u;obtain ⟨_,b,r⟩ := p
  exact ⟨_,drop_mem_FP a b,fun x => by simp only [s,r]⟩

theorem precise (u : coded e d t) (p : ∀ x, (t x).head≤d x) :
    emits e (fun x => (t x).oracleQuery) := by
  refine (after (front (plane u Γ.one) (head u)) (counts.const e 1)).of_eq ?_
  intro x
  apply List.ext_getElem
  · simp [color,word,min_eq_left (p x)]
  intro i l r
  rw [List.getElem_drop,List.getElem_take]
  simp only [color,word,List.getElem_map,List.getElem_range,Tape.oracleQuery,List.getElem_ofFn]
  simp only [Nat.add_comm 1 i]
  cases (t x).cells (i+1) <;> rfl

def initBit (z : W) (i : ℕ) (b : Γ) :=
  (i=0 ∧ b=Γ.start) ∨ (0 < i ∧
    ((i-1<z.length ∧
      ((Assignment.get z (i-1)=true ∧ b=Γ.one) ∨
       (¬Assignment.get z (i-1)=true ∧ b=Γ.zero))) ∨
     (¬i-1<z.length ∧ b=Γ.blank)))

theorem initial (z : W) (i : ℕ) (b : Γ) :
    initBit z i b ↔ (Tape.init (z.map Γ.ofBool)).cells i=b := by
  cases i with
  | zero => cases b <;> simp [initBit]
  | succ i =>
    by_cases h : i<z.length
    · rw [Tape.init_ofBool_cells_lt z i h]
      cases k : z[i] <;> cases b <;> simp [initBit,h,Assignment.get,k,Γ.ofBool]
    rw [Tape.init_ofBool_cells_ge z i (le_of_not_gt h)]
    cases b <;> simp [initBit,h]

theorem input (p : emits e f) (h : counts e d) :
    coded e d (fun x => Tape.init ((f x).map Γ.ofBool)) := by
  refine (counts.const e 0).emit.pair ?_
  apply pack
  intro b
  have i := idx e
  have z := counts.const (ext e) 0
  have k := i.sub (counts.const (ext e) 1)
  have l := k.lt p.size.up
  have u := bit p.up k
  have bitFn : reads (ext e) (fun x => initBit (f x.1) x.2 b) :=
    ((i.equal z).both (reads.triv _ _)).either ((z.lt i).both
      ((l.both ((u.both (reads.triv _ _)).either (u.neg.both (reads.triv _ _)))).either
        (l.neg.both (reads.triv _ _))))
  apply writes h
  exact bitFn.iff fun x => initial _ _ _

theorem empty (h : counts e d) : coded e d (fun _ => Tape.init []) := by
  simpa only [List.map_nil] using input (emits.const e []) h

end
end KnotRoundTrip.Next.Sparse
