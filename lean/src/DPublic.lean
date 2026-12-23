import DFill

/-! One global gate, no promise used in soundness. Search only for
a *larger candidate*, from a fixed polynomial-size set of guesses.
On every new panel its guesses include the actual top. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built candidate leading)
open Plain (sound price)
open Register (Gate)
open Guard (start)
open scoped Classical
noncomputable section

theorem f_active {p i n : W → ℕ} (b : UnaryFn p) (a : UnaryFn i) (t : UnaryFn n) :
    FPPred (fun z => activeAt (p z) (i z) (n z)) := by
  have r := b.add ((UnaryFn.const 2).mul a)
  exact (FPPred.eq t (r.add (UnaryFn.const 1))).or
    ((FPPred.lt b t).and ((FPPred.le t r).and
      (FPPred.eq ((t.sub b).mod (UnaryFn.const 2)) (UnaryFn.const 0))))

theorem f_last {k : W → ℕ} (a : UnaryFn k) : UnaryFn (fun z => last (k z)) :=
  ((UnaryFn.const 8).mul a).add (UnaryFn.const 1)

theorem f_high {k i j l t : W → ℕ} (a : UnaryFn k) (b : UnaryFn i) (c : UnaryFn j)
    (d : UnaryFn l) (r : UnaryFn t) :
    FPPred (fun z => high (k z) (i z) (j z) (l z) (t z)) :=
  (FPPred.eq r (UnaryFn.const 0)).or ((FPPred.eq r (f_last a)).or
    ((f_active (UnaryFn.const 0) b r).or ((f_active ((UnaryFn.const 2).mul a) c r).or
      (f_active ((UnaryFn.const 4).mul a) d r))))

theorem f_profile {k i j l : W → ℕ} (a : UnaryFn k) (b : UnaryFn i) (c : UnaryFn j)
    (d : UnaryFn l) : (fun z => List.ofFn (profile (k z) (i z) (j z) (l z)))∈FP := by
  let f := fun z => plan (k z) (i z) (j z) (l z)
  obtain ⟨v,h,t⟩ := f_high a.lift b.lift c.lift d.lift UnaryFn.index
  have fast : (fun z => (List.range (last (k z)+1)).map (f z))∈FP := by
    apply bitwise_mem_FP ((f_last a).add (UnaryFn.const 1)).mem_FP h
    intro z w
    refine congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr ?_)
    rw [←t]
    simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
    exact decide_eq_true_iff.symm
  apply mem_FP_of_eq fast
  intro z
  apply List.ext_getElem (by simp)
  intro n _ _
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn];rfl

theorem f_trial {k i j l : W → ℕ} {x : W → W} (a : UnaryFn k) (b : UnaryFn i)
    (c : UnaryFn j) (d : UnaryFn l) (p : x∈FP) :
    (fun z => trial (x z) (k z) (i z) (j z) (l z))∈FP :=
  Carrier.address_fp p (Cobham.appendFn_mem_FP (f_profile a b c d)
    (((UnaryFn.length p).sub (f_last a)).replicate_mem_FP true))

def win (x a h : W) := candidate x h ∧ leading a h
def lose (x a : W) := win x a (start x) ∨
  ∃ k < x.length+1, ∃ i < k, ∃ j < k, ∃ l < 2*k, win x a (trial x k i j l)
def rule : Gate := fun x a => decide (candidate x a ∧ ¬lose x a)

theorem check_win {x a h : W → W} (f : x∈FP) (q : a∈FP) (j : h∈FP) :
    FPPred (fun z => win (x z) (a z) (h z)) :=
  (Thread.candidate_fp f j).and (Thread.leading_fp q j)

theorem limited {m : W → ℕ} {test : W → ℕ → Prop} (p : UnaryFn m)
    (f : FPPred (fun z => test (pairFst z) (pairSnd z).length)) :
    FPPred (fun z => ∃ i < m z, test z i) :=
  (FPPred.exists_lt p f).of_iff (fun z => by simp)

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

theorem exact {k : ℕ} (u v : Data k) {y : W} (b : Built (source u v) y) :
    price (source u v) y (rule (source u v))=1 := by
  let x := source u v
  obtain ⟨w,m,_⟩ := Thread.max_unique x
  have test (a : W) (q : a∈Thread.ports x) (e : a<w) : lose x a := by
    have h : win x a w := ⟨m.1,(Thread.leading_iff _ _
      ((Thread.allowed.mp q).trans m.1.1.symm)).mpr e⟩
    rcases guesses u v w m with rfl|⟨i,j,l,rfl⟩
    · exact Or.inl h
    have le : last k ≤ x.length := fits _ _
    unfold last at le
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
end KnotRoundTrip.Next.Inside
