import CalibrateBudget

/-! Exponentially many literal old boards of the same length.
All require disjoint positive witnesses. Every one gives exactly
the same complete public P input for the fixed jobs. No original
coordinate is passed as input to either reverse compiler. -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

open Elevator.Middle (clause cert branch on_branch possibilities both compress)
def row (s : W) (i : ℕ) :=
  let b := Assignment.get s i
  clause (i+1) b b b
def source (s : W) : CNF :=
  clause (s.length+1) true true true :: (List.range s.length).map (row s)
def oldBoard (s : W) := pair (source s).encode []
def raw (s w : W) := pair (oldBoard s) (NameSwap.jobsFor w)
def witness (s : W) (b : Bool) := b::(s++[true])

theorem source_fp : (fun z => (source z).encode)∈FP := by
  have l := UnaryFn.length id_mem_FP
  have q := FPPred.getBit pairFst_mem_FP UnaryFn.index
  have r := Flags.indexed l row (Elevator.Middle.write_clause (UnaryFn.index.add (UnaryFn.const 1))
    q q q (constFn_mem_FP []))
  have t : FPPred (fun _ : W => true=true) := FPPred.const _
  exact Elevator.Middle.write_clause (l.add (UnaryFn.const 1)) t t t r
theorem board_fp : oldBoard∈FP := mem_FP_pair source_fp (constFn_mem_FP [])
theorem raw_fp : (fun a => raw (pairFst a) (pairSnd a))∈FP := by
  have w : NameSwap.jobsFor∈FP :=
    mem_FP_pair (constFn_mem_FP [false])
      (mem_FP_pair id_mem_FP ((UnaryFn.length id_mem_FP).replicate_mem_FP false))
  have t := mem_FP_pair (mem_FP_comp pairFst_mem_FP board_fp) (mem_FP_comp pairSnd_mem_FP w)
  exact t

theorem typed (s : W) : (source s).Is3CNF := by
  intro c h
  rcases List.mem_cons.mp h with rfl|p
  · rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
  rfl

theorem length (s t w : W) (h : s.length=t.length) : (raw s w).length=(raw t w).length := by
  have e (l : List ℕ) : (CNF.encode (l.map (row s))).length=(CNF.encode (l.map (row t))).length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,CNF.encode_cons,List.length_append,ih,row,clause,Clause.length_encode,
        List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]
  simp only [raw,oldBoard,pair_length,source,CNF.encode_cons,List.length_append,h,e]

theorem check (a : W) (i : ℕ) (b : Bool) :
    Clause.eval a (clause i b b b)=true ↔ Assignment.get a i=b := by
  simp only [clause,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
  cases b <;> cases Assignment.get a i <;> decide
theorem formula (s a : W) : CNF.eval a (source s)=true ↔
    Assignment.get a (s.length+1)=true ∧
    ∀ i<s.length, Assignment.get a (i+1)=Assignment.get s i := by
  simp only [source,CNF.eval_cons,Bool.and_eq_true,check]
  change (_ ∧ ((List.range s.length).map (row s)).all (Clause.eval a)=true) ↔ _
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,List.mem_range,row,check]

theorem real (s : W) (b : Bool) : cert (oldBoard s) b (witness s b) := by
  have l : s.length+1<(source s).encode.length+1 := by
    have p : clause (s.length+1) true true true∈source s := List.mem_cons_self
    have q : Lit.pos (s.length+1)∈clause (s.length+1) true true true := List.mem_cons_self
    exact Nat.lt_succ_of_le (((Clause.var_le_maxVar q).trans
      (CNF.clause_maxVar_le_maxVar p)).trans (CNF.maxVar_le_encode_length _))
  have u := (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (typed s)
  rw [cert,oldBoard,pairFst_pair,pairSnd_pair]
  refine ⟨⟨⟨_,rfl,by simp only [witness,List.length_cons,List.length_append,List.length_nil];omega,
    (formula _ _).mpr ?_⟩,u⟩,s++[true],rfl⟩
  refine ⟨?_,fun i h => ?_⟩
  · simp [witness,Assignment.get]
  simp [witness,Assignment.get,List.getElem?_append_left h]

theorem indistinguishable (s w : W) : compress (raw s w)=panel w := by
  have p (b : Bool) := (on_branch (oldBoard s) b).mpr
    (show branch (oldBoard s) b from ⟨_,real s b⟩)
  have t : possibilities (oldBoard s)=both := Prod.ext (p false) (p true)
  rw [raw,Elevator.Middle.no_reread,t];rfl
theorem actual (s w : W) : raw s w∈Elevator.Middle.original := by
  change Elevator.Middle.rawQuestion (pairFst (raw s w)) (pairSnd (raw s w))
  rw [Elevator.Middle.witness_side]
  apply (show Elevator.Middle.asks (compress (raw s w)) from by
    rw [indistinguishable];exact NameSwap.panel_yes _)

theorem forced {s a : W} (h : ThreeSAT.Witness (source s).encode a) :
    ∀ i<s.length, Assignment.get a (i+1)=Assignment.get s i := by
  obtain ⟨⟨t,e,_,u⟩,_⟩ := h
  have q := CNF.encode_injective e
  subst t
  exact ((formula _ _).mp u).2
theorem unique {s t a : W} (l : s.length=t.length)
    (h : ThreeSAT.Witness (source s).encode a) (v : ThreeSAT.Witness (source t).encode a) : s=t := by
  refine List.ext_getElem l ?_
  intro i p q
  have k := (forced h i p).symm.trans (forced v i q)
  simpa [Assignment.get,p,q] using k

theorem boards (w : W) (n : ℕ) :
    let Y := fun s : Fin n → Bool => raw (List.ofFn s) w
    Function.Injective Y ∧ (∀ s t, (Y s).length=(Y t).length) ∧
      (∀ s, Y s∈Elevator.Middle.original ∧ compress (Y s)=panel w) ∧
      (∀ F : W → W, ∀ s t, ThreeSAT.Witness (source (List.ofFn s)).encode (F (compress (Y s))) →
        ThreeSAT.Witness (source (List.ofFn t)).encode (F (compress (Y t))) → s=t) := by
  refine ⟨?_,fun _ _ => length _ _ _ (by simp),fun _ => ⟨actual _ _,indistinguishable _ _⟩,?_⟩
  · intro s t e
    have u := (pair_inj (pair_inj e).1).1
    have a : ThreeSAT.Witness (source (List.ofFn s)).encode (witness (List.ofFn s) false) := by
      simpa only [oldBoard,pairFst_pair] using (real (List.ofFn s) false).1
    have b := a
    rw [u] at b
    exact List.ofFn_injective (unique (by simp) a b)
  intro F s t g h
  rw [indistinguishable] at g h
  exact List.ofFn_injective (unique (by simp) g h)
end
end KnotRoundTrip.Next.Calibration
