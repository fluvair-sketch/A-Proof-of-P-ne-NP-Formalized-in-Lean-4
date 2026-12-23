import QuantGroups
import QuantSupply
import QuantRate
import QuantAnchors

/-! Compile independently supplied local formulas as a single
guard. The slice formulas need not agree or share their variables.
The phase and the two-slot protection are emitted only once. -/
namespace CoastlineQ.Quant.Groups
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width invariantOfCode)
open scoped Classical
noncomputable section

def legal (W : ℕ) (G : BoolFormula) := ∀ j∈G.vars, j<W
def labels (W : ℕ) (G : BoolFormula) : Finset Bits :=
  (Native.words W).filter fun x => G.eval (Table.atBit x)=true
theorem mem {W : ℕ} {G : BoolFormula} {x : Bits} :
    x∈labels W G ↔ x.length=W ∧ G.eval (Table.atBit x)=true := by
  rw [labels,Finset.mem_filter,Native.words_iff]

variable {ι : Type} {W : ℕ}
theorem joint (J : Finset ι) (G : ι → BoolFormula) (nonempty : J.Nonempty)
    (priced : ∀ i∈J, legal W (G i)) :
    ∃ F, legal W F ∧ F.size+1=∑ i∈J, ((G i).size+1) ∧
      ∀ x, F.eval x=true ↔ ∀ i∈J, (G i).eval x=true := by
  induction J using Finset.induction_on with
  | empty => simp at nonempty
  | @insert i J fresh ih =>
    have hi := priced i (Finset.mem_insert_self _ _)
    by_cases e : J.Nonempty
    · obtain ⟨F,h,l,v⟩ := ih e (fun j m => priced _ (Finset.mem_insert_of_mem m))
      refine ⟨.conj (G i) F,?_,?_,?_⟩
      · intro u mem
        simp only [BoolFormula.vars,Finset.mem_union] at mem
        exact mem.elim (hi u) (h u)
      · rw [Finset.sum_insert fresh,BoolFormula.size,←l]
        omega
      · intro x
        simp only [BoolFormula.eval,Bool.and_eq_true,v,Finset.forall_mem_insert]
    · rw [Finset.not_nonempty_iff_eq_empty.mp e]
      exact ⟨G i,hi,by simp,fun _ => by simp⟩

variable {P : Packet} {on : NativeJoin.Stage P.D.toTM.Q}
  {Z : BoolFormula} {L : Language} {N : ℕ}

def single (P : Packet) (on : NativeJoin.Stage P.D.toTM.Q)
    (i : Index P.D.toTM) (b : ℕ) :=
  ∃ F : BoolFormula, legal (width P.w) F ∧ F.size≤b ∧ good P on (labels (width P.w) F) i

theorem print {F : BoolFormula} (vars : legal (width P.w) F)
    (flag : Print.StageFits P.D P.w on Z) :
    let C := (Print.stageFormula P.w F Z).compileRaw (width P.w)
    C.WellFormed (width P.w) ∧
    C.encode.length≤Table.price (width P.w) (F.size+Z.size+18) ∧
    invariantOfCode (k:=2) P.D P.w C=
      Staged.protectedAt P id on (labels (width P.w) F) := by
  intro C
  let Q := Print.stageFormula P.w F Z
  have fit (x : Bits) : Table.fits (width P.w) {x} (fun y => Q.eval (Table.atBit y)) Q := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro j h
    simp only [Q,Print.stageFormula,BoolFormula.vars,Finset.mem_union] at h
    rcases h with h|h|h
    · exact vars _ h
    · exact flag.1 _ h
    · exact Print.safeFormula_vars _ _ h
  have pos : 0<width P.w := by unfold width;omega
  obtain ⟨wf,charge,_⟩ := Table.compiled pos _ (fit [])
  rw [show Q.size=F.size+Z.size+18 from Print.stageFormula_size _ _ _] at charge
  refine ⟨wf,charge,?_⟩
  funext t m a v
  let x := Native.query P.D P.w t m a v
  have len : x.length=width P.w := Native.fixed _ _ _
  have answer : value id (labels (width P.w) F) x=F.eval (Table.atBit x) := by
    apply Bool.eq_iff_iff.mpr
    rw [value_iff,id_eq,mem,and_iff_right len]
  have out : C.eval? x=some (Q.eval (Table.atBit x)) :=
    (Table.compiled pos _ (fit x)).2.2 x (Finset.mem_singleton_self _) len
  change (C.eval? x).getD false=
    (value id (labels (width P.w) F) x && (!on t m || NativeJoin.safePair a v))
  rw [out,answer]
  simp only [Q,Print.stageFormula,BoolFormula.eval,Option.getD_some,x,flag.2 t m a v,Print.safeFormula_eval]

/-- The budget is summed over the different formulas actually used.
In particular two formulas can cover many more than two action keys. -/
theorem fuse_paid (timing : Staged.Timing P on) (rel : Origin.reliable P.D.toTM L)
    (flag : Print.StageFits P.D P.w on Z) (J : Finset ι) (G : ι → BoolFormula)
    (legalOn : ∀ i∈J, legal (width P.w) (G i))
    (cover : ∀ k∈jobs P.D.toTM L, ∃ i∈J, good P on (labels (width P.w) (G i)) k)
    (bill : Table.price (width P.w) ((∑ i∈J, ((G i).size+1))+Z.size+18)≤N^3) :
    Staged.issued P id on N := by
  obtain ⟨i0,p0,_⟩ := cover _ (contains _ _)
  have choice (k : Index P.D.toTM) :
      ∃ i, k∈jobs P.D.toTM L → i∈J ∧ good P on (labels (width P.w) (G i)) k := by
    by_cases yes : k∈jobs P.D.toTM L
    · obtain ⟨i,inJ,g⟩ := cover k yes
      exact ⟨i,fun _ => ⟨inJ,g⟩⟩
    · exact ⟨i0,fun h => (yes h).elim⟩
  choose pick selected using choice
  let used := (jobs P.D.toTM L).image pick
  have sub : used⊆J := by
    intro j h
    obtain ⟨k,u,rfl⟩ := Finset.mem_image.mp h
    exact (selected k u).1
  have nonempty : used.Nonempty := ⟨pick none,Finset.mem_image_of_mem _ (contains _ _)⟩
  obtain ⟨F,v,n,e⟩ := joint used G nonempty (fun i m => legalOn _ (sub m))
  let s := fun k => labels (width P.w) (G (pick k))
  have same : labels (width P.w) F=fuse P.D.toTM L s := by
    ext x
    rw [mem,e,all]
    constructor
    · exact fun ⟨h,w⟩ k u => mem.mpr ⟨h,w _ (Finset.mem_image_of_mem _ u)⟩
    · intro h
      refine ⟨(mem.mp (h _ (contains _ _))).1,fun i u => ?_⟩
      obtain ⟨k,inK,rfl⟩ := Finset.mem_image.mp u
      exact (mem.mp (h k inK)).2
  have allGood := combine timing rel s (fun k u => (selected k u).2)
  obtain ⟨wf,price,equal⟩ := print v flag
  have bound : F.size+1≤∑ i∈J, ((G i).size+1) := by
    rw [n]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le _)
  refine ⟨_,labels (width P.w) F,⟨wf,price.trans ((Table.mono ?_).trans bill)⟩,
    equal,fun r l => ?_⟩
  · omega
  · rw [Native.clears,equal,same]
    exact allGood r l

theorem pay_each (timing : Staged.Timing P on) (rel : Origin.reliable P.D.toTM L)
    (flag : Print.StageFits P.D P.w on Z) {b : ℕ}
    (each : ∀ k∈jobs P.D.toTM L, single P on k b)
    (bill : Table.price (width P.w) ((jobs P.D.toTM L).card*(b+1)+Z.size+18)≤N^3) :
    Staged.issued P id on N := by
  have choice (i : Index P.D.toTM) :
      ∃ F : BoolFormula, i∈jobs P.D.toTM L →
        legal (width P.w) F ∧ F.size≤b ∧ good P on (labels (width P.w) F) i := by
    by_cases yes : i∈jobs P.D.toTM L
    · obtain ⟨f,h⟩ := each i yes;exact ⟨f,fun _ => h⟩
    · exact ⟨.tru,fun t => (yes t).elim⟩
  choose G ok using choice
  refine fuse_paid timing rel flag (jobs P.D.toTM L) G (fun i m => (ok i m).1)
    (fun i m => ⟨i,m,(ok i m).2.2⟩) ((Table.mono ?_).trans bill)
  have l : (∑ i∈jobs P.D.toTM L, ((G i).size+1)) ≤ ∑ _i∈jobs P.D.toTM L, (b+1) :=
    Finset.sum_le_sum (fun i m => Nat.succ_le_succ (ok i m).2.1)
  rw [Finset.sum_const,smul_eq_mul] at l
  omega

theorem uniform (timing : Staged.Timing P on) (rel : Origin.reliable P.D.toTM L)
    (flag : Print.StageFits P.D P.w on Z)
    (clock : P.w=2*N+3) (n : 1024≤N)
    (room : 64*((jobs P.D.toTM L).card+1)≤N*Nat.sqrt N)
    (small : Z.size≤Rate.share N (jobs P.D.toTM L).card)
    (each : ∀ k∈jobs P.D.toTM L, single P on k (Rate.share N (jobs P.D.toTM L).card)) :
    Staged.issued P id on N := by
  apply pay_each timing rel flag each
  rw [clock,show width (2*N+3)=14*N+27 by unfold width;omega]
  exact Rate.bound n (Finset.card_pos.mpr ⟨_,contains _ _⟩) room small

end
end CoastlineQ.Quant.Groups
#print axioms CoastlineQ.Quant.Groups.fuse_paid
#print axioms CoastlineQ.Quant.Groups.uniform
