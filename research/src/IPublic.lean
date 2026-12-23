import IFill

/-! A single global polynomial-time control for the one-copy panels.
Soundness is checked on arbitrary words. Completeness of the bounded
list of high certificates is only claimed on these particular panels. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built candidate)
open Plain (sound price)
open Register (Gate)
open Guard (start)
open Inside (Data win limited check_win)
open Ports (Bits)
open scoped Classical
noncomputable section
attribute [local irreducible] print
abbrev W := Bits
variable {k : ℕ}

theorem guesses (u v : Data k) (w : W) (m : Thread.best (data u v) w) :
    w=start (data u v) ∨
      ∃ (i j : Fin k) (l : Fin (2*k)), w=trial (data u v) k i.val j.val l.val := by
  let x := data u v
  have st := (offered (Inside.blank u v)).1
  have eq : x.length+1=endIndex k+1+(x.length-endIndex k) := by
    have l : endIndex k ≤ x.length := fits _ _
    omega
  have ok : x∈ThreeSAT.language := (ThreeSAT.mem_language_iff_witness _).mpr ⟨[],blank (Inside.blank u v)⟩
  have side := (Thread.answer m).1.mpr ok
  have lit : ThreeSAT.Witness x (Shores.payload w) := (Thread.answer m).2.mpr ok
  cases w with
  | nil => contradiction
  | cons c a =>
    change c=true at side;subst c
    have h : ThreeSAT.Witness (data u v) (pairFst a) := lit
    have n := ThreeSAT.witness_length_le _ _ h
    have l : (true::a).length=Shores.span (data u v) := m.1.1
    rw [List.length_cons,Shores.span] at l
    by_cases on' : Assignment.get (pairFst a) 0=true
    · obtain ⟨i,j,b,r,hi,t⟩ := expand h on'
      right
      refine ⟨i,j,b,le_antisymm ?_ (m.2 _ t)⟩
      let f := profile k i.val j.val b.val
      have rep : trial x k i.val j.val b.val=Fan.column f (x.length-endIndex k) := by
        rw [trial,Fan.column,← eq,Shores.span,
          show 2*x.length+6=2*(x.length+1)+4 by omega]
      change true::a≤trial x k i.val j.val b.val
      rw [rep,Fan.col_form]
      dsimp only [x] at eq ⊢
      exact Shape.prepend_le (Fan.upper_word _ _ _ (by omega) r (by omega) hi)
    left
    apply le_antisymm _ (m.2 _ st)
    apply Shape.prepend_le
    exact Peak.upper 0 (Shores.span (data u v)-3) a
      (by unfold Shores.span;omega) (Bool.eq_false_iff.mpr on')


theorem pattern (k i j l : ℕ) :
    List.ofFn (profile k i j l)=lead++List.ofFn (Inside.profile k i j l) := by
  apply List.ext_getElem (by rw [List.length_ofFn,List.length_append,List.length_ofFn,
    lead,List.length_replicate,endIndex];omega)
  intro t _ _
  rw [List.getElem_ofFn]
  by_cases p : t<10
  · rw [List.getElem_append_left (show t<lead.length from p)]
    simp only [profile,ite_eq_left p,lead,List.getElem_replicate]
  rw [List.getElem_append_right (show lead.length≤t from le_of_not_gt p)]
  rw [List.getElem_ofFn]
  simp only [profile,ite_eq_right p,lead,List.length_replicate,Inside.profile]

theorem f_trial {k i j l : W → ℕ} {x : W → W} (a : UnaryFn k) (b : UnaryFn i)
    (c : UnaryFn j) (d : UnaryFn l) (h : x∈FP) :
    (fun z => trial (x z) (k z) (i z) (j z) (l z)) ∈ FP := by
  have f := Cobham.appendFn_mem_FP (constFn_mem_FP lead) (Inside.f_profile a b c d)
  have cap := (Inside.f_last a).add (UnaryFn.const 10)
  have ok := Carrier.address_fp h (Cobham.appendFn_mem_FP f
    (((UnaryFn.length h).sub cap).replicate_mem_FP true))
  refine mem_FP_of_eq ok (fun z => ?_)
  rw [trial,Fan.fill,pattern];rfl

def lose (x a : W) := win x a (start x) ∨
  ∃ k < x.length+1, ∃ i < k, ∃ j < k, ∃ l < 2*k, win x a (trial x k i j l)
def rule : Gate := fun x a => decide (candidate x a ∧ ¬lose x a)

theorem public_rule : Public rule := by
  have head := check_win pairFst_mem_FP pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP Guard.start_fp)
  have ok : FPPred (fun z => lose (pairFst z) (pairSnd z)) := by
    apply head.or
    refine limited ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)) ?_
    refine limited UnaryFn.index ?_
    refine limited UnaryFn.index.lift ?_
    refine limited ((UnaryFn.const 2).mul UnaryFn.index.lift.lift) ?_
    have pair₄ := mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP
      (mem_FP_comp pairFst_mem_FP pairFst_mem_FP))
    exact check_win (mem_FP_comp pair₄ pairFst_mem_FP)
      (mem_FP_comp pair₄ pairSnd_mem_FP) (f_trial UnaryFn.index.lift.lift.lift
        UnaryFn.index.lift.lift UnaryFn.index.lift UnaryFn.index (mem_FP_comp pair₄ pairFst_mem_FP))
  exact ((Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).and ok.not).of_iff
    fun _ => decide_eq_true_iff.symm

theorem safe {x y : W} (b : Built x y) : sound x y (rule x) := by
  intro a q h
  apply (b.2.2 _ ((b.2.1 _).mpr (Thread.allowed.mp q))).mpr
  intro m
  have impossible {w : W} (t : win x a w) : False :=
    not_lt_of_ge (m.2 _ t.1) ((Thread.leading_iff _ _ t.2.1).mp t.2)
  apply of_decide_eq_false h
  refine ⟨m.1,?_⟩
  rintro (e|⟨_,_,_,_,_,_,_,_,e⟩) <;> exact impossible e

theorem cost_one {k : ℕ} (u v : Data k) {y : W} (b : Built (data u v) y) :
    price (data u v) y (rule (data u v))=1 := by
  let x := data u v
  obtain ⟨w,m,_⟩ := Thread.max_unique x
  have test (a : W) (q : a∈Thread.ports x) (e : a<w) : lose x a := by
    have h : win x a w := ⟨m.1,(Thread.leading_iff _ _
      ((Thread.allowed.mp q).trans m.1.1.symm)).mpr e⟩
    rcases guesses u v w m with rfl|⟨i,j,l,rfl⟩
    · exact Or.inl h
    have le : endIndex k ≤ x.length := fits _ _
    unfold endIndex Inside.last at le
    exact Or.inr ⟨k,by omega,i.val,i.isLt,j.val,j.isLt,l.val,l.isLt,h⟩
  apply ((Plain.tight b _).mpr _).2
  intro a q
  apply Bool.eq_iff_iff.mpr
  rw [Thread.marked,decide_eq_true_iff]
  refine ⟨?_,fun h => Plain.says_no b h _ (safe b)⟩
  intro t
  obtain ⟨p,no⟩ := of_decide_eq_true t
  exact (Thread.singleton b ((Thread.missing b _).mpr m) _).mpr
    (le_antisymm (m.2 _ p) (le_of_not_gt fun l => no (test a q l)))


end
end KnotRoundTrip.Next.Floor
