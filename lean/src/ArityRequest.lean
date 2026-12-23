import ArityRecovery

/-! Read the entire problem from the middle board. The answer relation for the original address and the original bounded witness verifier require no callback into the source. This verification step alone is unconditionally polynomial. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

open Shores (span side payload)
open Thread (leading candidate)
variable {f g : W → W}
def frame (z : W) := 2*readWidth z+4
theorem frame_size (x : W) : frame (word x)=span x := by
  rw [frame,known_width,arity,span];omega
theorem short_enough (x : W) : span x≤(word x).length := by
  have a := room (arity x)
  rw [space,arity] at a
  rw [span,length];omega
def named (z a : W) :=
  a.length=frame z ∧ (a=List.replicate (frame z) false ∨ side a=true ∧ permits z (payload a))
theorem correct (x a : W) : named (word x) a ↔ candidate x a := by
  rw [named,frame_size,tests];rfl
theorem frame_fp : UnaryFn frame :=
  ((UnaryFn.const 2).mul read_fp).add (UnaryFn.const 4)
theorem permit_fp (u : f∈FP) (v : g∈FP) : FPPred (fun z => permits (f z) (g z)) := by
  have h := mem_FP_comp u print_fp
  have r := take_mem_FP v ((UnaryFn.length h).add (UnaryFn.const 1))
  exact (FPPred.le (UnaryFn.length v) (read_fp.comp u)).and (verify h r)
theorem named_fp (u : f∈FP) (v : g∈FP) : FPPred (fun z => named (f z) (g z)) := by
  have k := frame_fp.comp u
  have h := mem_FP_comp (drop_mem_FP v (UnaryFn.const 1)) pairFst_mem_FP
  exact (FPPred.eq (UnaryFn.length v) k).and
    ((Board.eq_fp v (k.replicate_mem_FP false)).or ((Shores.side_fp v).and (permit_fp u h)))

def trial (z a b : W) := named z a ∧ ¬(named z b ∧ leading a b)
def checks : Language := {r | trial (pairFst (pairFst r)) (pairSnd (pairFst r)) (pairSnd r)}
theorem quick : checks∈P := by
  have u := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have v := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact FPPred.mem_P ((named_fp u v).and
    ((named_fp u pairSnd_mem_FP).and (Thread.leading_fp v pairSnd_mem_FP)).not)
theorem test (x a b : W) :
    pair (pair (word x) a) b∈checks ↔
      candidate x a ∧ ¬(candidate x b ∧ leading a b) := by
  simp only [checks,trial,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,correct]
def complete (H : W → W) := ∀ x, Thread.best x (H (word x))
theorem selected (e : P=NP) : ∃ H∈FP, complete H := by
  obtain ⟨R,v,g⟩ := ReturnSearch.sigma_selector e Polynomial.X Polynomial.X quick
  refine ⟨R,v,fun x => ?_⟩
  have q : word x∈polyExistsLang Polynomial.X (polyForallLang Polynomial.X checks) := by
    obtain ⟨h,m,_⟩ := Thread.max_unique x
    refine mem_polyExistsLang.mpr ⟨h,?_,mem_polyForallLang.mpr ?_⟩
    · rw [Polynomial.eval_X,m.1.1];exact short_enough _
    intro b _
    refine (test _ _ _).mpr ⟨m.1,?_⟩
    rintro ⟨c,r⟩
    exact (not_lt_of_ge (m.2 b c)) ((Thread.leading_iff _ _ r.1).mp r)
  have w := (g _ q).2
  have c := ((test _ _ _).mp (w [] (Nat.zero_le _))).1
  refine ⟨c,fun b t => le_of_not_gt fun r => ?_⟩
  have h := (test _ _ _).mp (w b (by
    rw [Polynomial.eval_X,pair_length,t.1];have := short_enough x;omega))
  exact h.2 ⟨t,(Thread.leading_iff _ _ (c.1.trans t.1.symm)).mpr r⟩

end
end KnotRoundTrip.Next.Scope.Arity
