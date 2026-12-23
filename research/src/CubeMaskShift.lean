import CubeMasks
import CubeMaskState

/-! Transport the existing fixed-size three-literal check to the first
physical address field. Its assignment comes from that field alone. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.SAT Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Shore.Pick (Block atom piece checkList stream bounded satisfies bit)
open BoolFormula (var neg conj disj)
open scoped Classical
noncomputable section
variable {w n i k t : ℕ} {D : TMDesc} {x : W}

def shift (w : ℕ) (p : Lit) : Lit := ⟨p.sign,5*w+p.var⟩
def moved (w : ℕ) (s : Block) : Block :=
  ⟨shift w s.first,shift w s.second,shift w s.third⟩
def relocated (w : ℕ) (x : W) (j : ℕ) := moved w (stream x j)
def form (w : ℕ) (x : W) := checkList (relocated w x) x.length

def number : Writable → ℕ
  | .work i => i
  | .out i => i
def out : Writable → Bool
  | .work _ => false
  | .out _ => true

theorem wired (a : Writable) (w : ℕ) :
    keepAddressBits w a = out a :: Nat.toBits w (number a) := by cases a <;> rfl

theorem literal (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (small : i<w) :
    Coast.Table.atBit (query D w t m a v) (5*w+i+1) =
      Assignment.get (Nat.toBits w (number (a 0))) i := by
  rw [format,List.append_assoc,List.append_assoc (keepAddressBits w _),wired (a 0),
    Coast.Table.atBit,List.getElem?_append_right (by rw [head_size];omega),head_size,
    show 5*w+i+1-5*w=i+1 by omega,
    List.getElem?_append_left (by rw [List.length_cons,Nat.length_toBits];omega)]
  rfl

theorem eval_atom (m : Meta D.toTM.Q) (a : Addr) (v : Ink)
    (p : Lit) (small : p.var<w) :
    (atom (shift w p)).eval (Coast.Table.atBit (query D w t m a v)) =
    Lit.eval (Nat.toBits w (number (a 0))) p := by
  have eval_bit (s : ℕ → Bool) (b : Bool) : (bit b).eval s=b := by cases b <;> rfl
  simp only [atom,shift,BoolFormula.eval,eval_bit,literal _ _ _ small,Lit.eval]
  cases p.sign <;> cases Assignment.get (Nat.toBits w (number (a 0))) p.var <;> rfl

theorem eval_block (m : Meta D.toTM.Q) (a : Addr) (v : Ink)
    (z : Block) (ok : ∀ l∈z.clause, l.var<w) :
    (piece (moved w z)).eval (Coast.Table.atBit (query D w t m a v)) =
    Clause.eval (Nat.toBits w (number (a 0))) z.clause := by
  have e (l : Lit) (k : l∈z.clause) := eval_atom (t:=t) m a v l (ok _ k)
  simp [moved,piece,BoolFormula.eval,e z.first (by simp [Block.clause]),
    e z.second (by simp [Block.clause]),e z.third (by simp [Block.clause]),
    Block.clause,Clause.eval]

theorem valid (l : x.length<w) : Groups.legal (width w) (form w x) := by
  have g : bounded (relocated w x) x.length (5*w+x.length) := by
    intro j h p m
    have k := Shore.Pick.ranges x x.length j h
    simp only [relocated,moved,Block.clause,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    all_goals exact Nat.add_le_add_left (k _ (by simp [Block.clause])) _
  exact Shore.Pick.fits_time g (by unfold width;omega)

theorem eval_form (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (l : x.length<w) :
    (form w x).eval (Coast.Table.atBit (query D w t m a v))=true ↔
      satisfies (stream x) x.length (Nat.toBits w (number (a 0))) := by
  have g (n : ℕ) :
      (checkList (relocated w x) n).eval (Coast.Table.atBit (query D w t m a v))=true ↔
      satisfies (stream x) n (Nat.toBits w (number (a 0))) := by
    induction n with
    | zero => simp [checkList,satisfies,BoolFormula.eval]
    | succ n ih =>
      have good (p : Lit) (u : p∈(stream x n).clause) : p.var<w :=
        (Shore.Pick.ranges x (n+1) n (by omega) _ u).trans_lt l
      rw [checkList,BoolFormula.eval,Bool.and_eq_true,ih,
        show relocated w x n=moved w (stream x n) from rfl,eval_block m a v _ good]
      constructor
      · rintro ⟨a,b⟩ j u
        rcases Nat.lt_succ_iff_lt_or_eq.mp u with k|rfl
        · exact a j k
        exact b
      exact fun k => ⟨fun j u => k j (by omega),k n (by omega)⟩
  exact g _

end
end KnotRoundTrip.Next.Saturation.Mask
