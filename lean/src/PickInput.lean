import PickFields

/-! A left-to-right scan of the original, unary, three-literal format.
Reading past the end contributes only a tautology. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {a : BoolFormula} {x y r : Bits} {φ : CNF}

structure Block where
  first : Lit
  second : Lit
  third : Lit

def Block.clause (b : Block) : Clause := [b.first,b.second,b.third]
def literal (x : Bits) : Lit := ⟨atBit (pairFst x) 0,(pairFst x).length-1⟩
def step (x : Bits) := (pairSnd (pairSnd (pairSnd x))).drop 2
def nextBlock (x : Bits) : Block :=
  ⟨if x=[] then Lit.pos 0 else literal x,literal (pairSnd x),literal (pairSnd (pairSnd x))⟩
def stream (x : Bits) (j : ℕ) := nextBlock (step^[j] x)
def satisfies (f : ℕ → Block) (n : ℕ) (x : Bits) :=
  ∀ j<n, Clause.eval x (f j).clause=true
def bounded (f : ℕ → Block) (n k : ℕ) :=
  ∀ j<n, ∀ l∈(f j).clause, l.var≤k

theorem size_step (x : Bits) : (step x).length≤x.length := by
  unfold step
  rw [List.length_drop]
  exact (Nat.sub_le _ _).trans ((pairSnd_length_le _).trans
    ((pairSnd_length_le _).trans (pairSnd_length_le _)))

theorem ranges (x : Bits) (n : ℕ) : bounded (stream x) n x.length := by
  have l (y : Bits) : (literal y).var≤y.length := (Nat.sub_le _ _).trans (pairFst_length_le _)
  have u (j : ℕ) : (step^[j] x).length≤x.length := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [Function.iterate_succ_apply'];exact (size_step _).trans ih
  intro j _ k g
  let z := step^[j] x
  have a := pairSnd_length_le z
  have b := pairSnd_length_le (pairSnd z)
  change k∈(nextBlock z).clause at g
  simp only [nextBlock,Block.clause,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl
  · split
    · exact Nat.zero_le _
    exact (l _).trans (u j)
  · exact (l _).trans (a.trans (u j))
  exact (l _).trans (b.trans (a.trans (u j)))

theorem from_pair (l : Lit) (x : Bits) : literal (pair l.encodeRaw x)=l := by
  cases l
  simp [literal,atBit,pairFst_pair,Lit.encodeRaw]

theorem loaded (p q r : Lit) (φ : CNF) :
    let x := CNF.encode ([p,q,r]::φ)
    (nextBlock x).clause=[p,q,r] ∧ step x=φ.encode := by
  let y := true::false::φ.encode
  let x := pair p.encodeRaw (pair q.encodeRaw (pair r.encodeRaw y))
  have e : CNF.encode ([p,q,r]::φ)=x := by
    simp [x,y,pair,delimit,CNF.encode,Clause.encode,doubleBits]
  have ne : x≠[] := fun h => by
    have l := congrArg List.length h
    rw [show x=pair p.encodeRaw (pair q.encodeRaw (pair r.encodeRaw y)) from rfl,
      pair_length,List.length_nil] at l
    omega
  dsimp only
  rw [e]
  simp only [nextBlock,ite_eq_right ne,Block.clause,step]
  simp [x,y,pairSnd_pair,from_pair]

theorem read_all (shape : φ.Is3CNF) (v : φ.length≤n) (y : Bits) :
    satisfies (stream φ.encode) n y ↔ CNF.eval y φ=true := by
  induction φ generalizing n with
  | nil =>
    have clean (j : ℕ) : step^[j] []=[] := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',ih];rfl
    refine ⟨fun _ => rfl,fun _ j _ => ?_⟩
    rw [stream,CNF.encode_nil,clean]
    change ((Assignment.get y 0 == true) || ((Assignment.get y 0 == false) ||
      ((Assignment.get y 0 == false) || false)))=true
    cases Assignment.get y 0 <;> rfl
  | cons c φ ih =>
    have len := shape c List.mem_cons_self
    obtain ⟨p,q,r,rfl⟩ := List.length_eq_three.mp len
    have h : CNF.Is3CNF φ := fun c g => shape c (List.mem_cons_of_mem _ g)
    rw [List.length_cons] at v
    cases n with
    | zero => omega
    | succ n =>
      have b := ih h (show φ.length≤n by omega)
      obtain ⟨u,w⟩ := loaded p q r φ
      rw [CNF.eval_cons,Bool.and_eq_true,←b]
      constructor
      · intro g
        refine ⟨?_,fun j l => ?_⟩
        · rw [←u]; exact g 0 (Nat.succ_pos _)
        have a := g (j+1) (by omega)
        rw [stream,Function.iterate_succ_apply,w] at a
        exact a
      rintro ⟨d,g⟩ (j|j) l
      · rw [stream,Function.iterate_zero_apply,u];exact d
      rw [stream,Function.iterate_succ_apply,w]
      exact g _ (by omega)

theorem sufficient (φ : CNF) : φ.length≤φ.encode.length := by
  induction φ with
  | nil => exact le_rfl
  | cons c φ ih => simp only [List.length_cons,CNF.encode,List.length_append];omega

end
end KnotRoundTrip.Next.Shore.Pick
