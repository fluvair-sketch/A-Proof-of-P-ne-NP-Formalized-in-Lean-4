import TandemParity

/-! The only dynamic data are the visible P board and the
literal of a publicly reconstructed three-literal stream. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

variable {X : Bits → Bits}
theorem message_fp : message∈FP :=
  mem_FP_comp (Elevator.Middle.col_fp false) ThreeSAT.reduction_mem_FP

structure Easy (l : Bits → Lit) : Prop where
  index : UnaryFn (fun x => (l x).var)
  sign : FPPred (fun x => (l x).sign=true)

theorem simple (e : X∈FP) : Easy (fun x => Pick.literal (X x)) := by
  have q := mem_FP_comp e pairFst_mem_FP
  exact ⟨(UnaryFn.length q).sub (UnaryFn.const 1),FPPred.getBit q (UnaryFn.const 0)⟩

theorem leading (e : X∈FP) : Easy (fun x => (Pick.nextBlock (X x)).first) := by
  have q := simple e
  have r : FPPred (fun x => X x=[]) := BarrierRoundTrip.Board.eq_fp e (constFn_mem_FP [])
  refine ⟨q.index.of_eq ?_,(r.or q.sign).of_iff ?_⟩
  · intro x
    by_cases d : X x=[]
    · rw [d];rfl
    simp [Pick.nextBlock,d]
  intro x
  by_cases d : X x=[]
  · simp [Pick.nextBlock,d,Lit.pos]
  simp [Pick.nextBlock,d]

def getAt (x : Bits) := (Pick.step^[(pairSnd x).length]) (message (pairFst x))
theorem at_fp : getAt∈FP := by
  have step : Pick.step∈FP := drop_mem_FP
    (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) (UnaryFn.const 2)
  have s := mem_FP_comp pairFst_mem_FP message_fp
  have run := iterate_mem_FP_of_step_le step s pairSnd_mem_FP 0
    (fun x j _ => by rw [Function.iterate_succ_apply'];exact Pick.size_step _)
  exact run

def datum (i : Fin 3) (x : Bits) := code (formula (pairFst x)) ((pairSnd x).length,i)
theorem data_fp (i : Fin 3) : Easy (datum i) := by
  have t := mem_FP_comp at_fp pairSnd_mem_FP
  fin_cases i
  · exact leading at_fp
  · exact simple t
  exact simple (mem_FP_comp t pairSnd_mem_FP)

theorem slot {W : Bits → Port} (b : Bool) (g : UnaryFn (fun x => position (W x))) :
    UnaryFn (fun x => loc (pairFst x) b (W x)) :=
  (Overall.size_fp.lift.add ((UnaryFn.const 2).mul g)).add (UnaryFn.const b.toNat)
theorem copy_fp (b : Bool) (i : Fin 3) :
    UnaryFn (fun x => copy (pairFst x) b (pairSnd x).length i) := by
  apply slot (W:=fun x => .inl (.inr ((pairSnd x).length,i)))
  exact (((UnaryFn.const 10).mul UnaryFn.index).add (UnaryFn.const 1)).add (UnaryFn.const (3*i.val))
theorem aux_fp (b : Bool) (i : Fin 3) (d : Bool) :
    UnaryFn (fun x => aux (pairFst x) b (pairSnd x).length i d) := by
  apply slot (W:=fun x => .inr (((pairSnd x).length,i),d))
  cases d
  · exact (((UnaryFn.const 10).mul UnaryFn.index).add (UnaryFn.const 2)).add (UnaryFn.const (3*i.val))
  exact (((UnaryFn.const 10).mul UnaryFn.index).add (UnaryFn.const 3)).add (UnaryFn.const (3*i.val))
theorem use_fp (b d : Bool) (i : Fin 3) :
    UnaryFn (fun x => useVar (pairFst x) b d (pairSnd x).length i) := by
  cases d
  · exact copy_fp b i
  apply slot (W:=fun x => .inl (.inl (datum i x).var))
  exact (UnaryFn.const 10).mul (data_fp i).index

end
end KnotRoundTrip.Next.Shore.Tandem
