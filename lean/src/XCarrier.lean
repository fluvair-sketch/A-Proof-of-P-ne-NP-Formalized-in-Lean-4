import AColour

/-! A common easy input family used to test what can really be inferred
from very large invariants. All original formulas accept [true]. On the
guarded formula, [] and every short enough string beginning with 11
are witnesses. The highest address is computable without the source. -/
namespace KnotRoundTrip.Next.Carrier
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best)
open Shores (span payload)
open scoped Classical
noncomputable section

def clause (b : Bool) : Clause := [Lit.pos 0,⟨b,0⟩,Lit.pos 0]
def source (t : W) := CNF.encode (t.map clause)
def board (t : W) := Guard.word (source t)
def blocks (k : ℕ) (t : W) := (CNF.to3Aux k (Guard.guarded (t.map clause))).1

theorem source_fp : source∈FP := by
  let emit := fun b : Bool => (clause b).encode ++ [true,false]
  let f := fun z => if Assignment.get (pairFst z) (pairSnd z).length then emit true else emit false
  have fe : f∈FP := (FPPred.getBit pairFst_mem_FP UnaryFn.index).ite_mem_FP
    (constFn_mem_FP _) (constFn_mem_FP _)
  have value (s : W) : source s=s.flatMap emit := by
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.flatMap_cons,← ih];rfl
  refine mem_FP_of_eq (flatMap_range_mem_FP fe id_mem_FP) fun s => ?_
  have recode : (List.range s.length).map (Assignment.get s) = s := by
    apply List.ext_getElem (by simp)
    intro j _ h;simp [Assignment.get,h]
  rw [value]
  conv_rhs => rw [← recode,List.flatMap_map]
  apply congrArg (fun g : ℕ → W => (List.range s.length).flatMap g)
  funext i
  simp only [f,pairFst_pair,pairSnd_pair,List.length_replicate]
  cases Assignment.get s i <;> rfl

theorem board_fp : board∈FP := mem_FP_comp source_fp Guard.word_fp

theorem solved (t : W) : ThreeSAT.Witness (source t) [true] := by
  have ok : CNF.Is3CNF (t.map clause) := by
    intro c m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m;rfl
  refine ⟨⟨_,rfl,Nat.succ_le_succ (Nat.zero_le _),?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr ok⟩
  apply List.all_eq_true.mpr
  intro c m
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m;rfl

theorem raw (t : W) (k : ℕ) : (CNF.to3Aux k (t.map clause)).1 = t.map clause := by
  induction t generalizing k with
  | nil => rfl
  | cons b t ih =>
    rw [List.map_cons,CNF.to3Aux]
    dsimp only
    rw [ih]
    simp only [clause,Clause.to3CNF,List.cons_append,List.nil_append]

theorem generated (t : W) :
    board t=CNF.encode (blocks (Guard.counter (t.map clause)) t) := by
  have h : ThreeSAT.reduction (source t)=CNF.encode (t.map clause) := by
    rw [ThreeSAT.reduction,source,CNF.decode?_encode]
    dsimp only
    rw [raw]
  exact Guard.exact h

theorem tail (k : ℕ) : blocks k []=[[Lit.negVar 0,Lit.pos 0,Lit.negVar 0]] := by
  simp only [blocks,Guard.guarded,List.map_nil,List.nil_append,Guard.pin,Guard.tail,
    CNF.to3Aux,Clause.to3CNF,List.append_nil]

theorem step (b : Bool) (t : W) (k : ℕ) :
    blocks k (b::t) =
      [Lit.negVar 0,Lit.pos 1,Lit.pos k]::[Lit.negVar k,⟨b,1⟩,Lit.pos 1]::blocks (k+1) t := by
  change (CNF.to3Aux k (Guard.prepend (clause b) :: Guard.guarded (t.map clause))).1=_
  rw [CNF.to3Aux]
  simp only [Guard.prepend,Guard.pin,clause,Clause.mapVar,List.map_cons,List.map_nil,
    Clause.to3CNF,List.cons_append,List.nil_append]
  rfl

theorem faithful (a b : W) (k l : ℕ) (e : blocks k a=blocks l b) : a=b := by
  induction a generalizing b k l with
  | nil =>
    cases b with
    | nil => rfl
    | cons b v =>
      rw [tail,step] at e
      have bad := (List.cons.inj e).2
      contradiction
  | cons a u ih =>
    cases b with
    | nil =>
      rw [step,tail] at e
      have bad := (List.cons.inj e).2
      contradiction
    | cons b v =>
      rw [step,step] at e
      have f := List.cons.inj (List.cons.inj e).2
      have h : a=b := congrArg (fun t : Lit => t.1)
        (List.cons.inj (List.cons.inj f.1).2).1
      rw [h,ih _ _ _ f.2]

theorem inject : Function.Injective board := by
  intro a b e
  rw [generated,generated] at e
  exact faithful _ _ _ _ (CNF.encode_injective e)

theorem room (t : W) (k : ℕ) : 14+2*t.length ≤ (CNF.encode (blocks k t)).length := by
  induction t generalizing k with
  | nil => rw [tail];decide
  | cons b t ih =>
    have h := ih (k+1)
    rw [step,CNF.encode_cons,CNF.encode_cons]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem enough (t : W) : 14+2*t.length≤(board t).length := by
  rw [generated];exact room _ _

theorem eval (t u : W) (k : ℕ) :
    CNF.eval (true::true::u) (blocks k t)=true := by
  induction t generalizing k with
  | nil => rw [tail];rfl
  | cons b t ih =>
    rw [step,CNF.eval_cons,CNF.eval_cons,ih]
    simp [Clause.eval,Lit.eval,Lit.pos,Lit.negVar,Assignment.get]

theorem witness {t u : W} (r : u.length+2 ≤ (board t).length+1) :
    ThreeSAT.Witness (board t) (true::true::u) := by
  refine ⟨⟨_,generated t,r,eval t u _⟩,(Guard.empty (source t)).2⟩

end
end KnotRoundTrip.Next.Carrier
