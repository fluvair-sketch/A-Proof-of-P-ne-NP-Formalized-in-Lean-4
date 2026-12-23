import FourthTrim

/-! Bounded changes are used only as a polynomial upper bound on a family of known satisfiable panels. No search for the four-control continuation is part of this verifier. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

def toggle (w : W) (i : ℕ) :=
  Assignment.ofFn w.length (fun j => if i=j then !(Assignment.get w j) else Assignment.get w j)
def nearby (P : W → Prop) : ℕ → W → Prop
  | 0,w => P w
  | r+1,w => ∃ i<w.length+1, nearby P r (toggle w i)
variable {P : W → Prop} {S : SetOfPins} {r : ℕ}

theorem length (w : W) (i : ℕ) : (toggle w i).length=w.length := Assignment.ofFn_length _ _
theorem exists_entry (t : nearby P r w) : ∃ v, P v := by
  induction r generalizing w with
  | zero => exact ⟨_,t⟩
  | succ r ih =>
    obtain ⟨i,_,y⟩ := t
    exact ih y
theorem identical (d : w.length=y.length) (l : ∀ i<w.length, Assignment.get w i=Assignment.get y i) :
    w=y := by
  apply List.ext_getElem d
  intro i g k
  simpa [Assignment.get,g,k] using l i g
theorem can (y : W) (v : P y) (g : w.length=y.length) (n : S.card≤r)
    (h : ∀ i<w.length, i∉S → Assignment.get w i=Assignment.get y i) : nearby P r w := by
  induction r generalizing S w with
  | zero =>
    have e : S=∅ := Finset.card_eq_zero.mp (by omega)
    have d := identical g (fun i q => h i q (by simp [e]))
    exact (show P w from d ▸ v)
  | succ r ih =>
    by_cases b : ∃ i<w.length, Assignment.get w i≠Assignment.get y i
    · obtain ⟨i,f,k⟩ := b
      have m : i∈S := Classical.byContradiction fun t => k (h i f t)
      refine ⟨i,by omega,ih (S:=S.erase i) ((length _ _).trans g)
        (by rw [Finset.card_erase_of_mem m];omega) ?_⟩
      intro j l u
      rw [length] at l
      rw [toggle,Assignment.ofFn_get _ l]
      by_cases e : i=j
      · subst j;rw [ite_eq_left rfl]
        exact (by decide : ∀ a b : Bool, a≠b → (!a)=b) _ _ k
      rw [ite_eq_right e];exact h _ l fun s => u (Finset.mem_erase.mpr ⟨Ne.symm e,s⟩)
    push Not at b
    refine ⟨w.length,by omega,ih (S:=∅) ((length _ _).trans g) (by simp) ?_⟩
    intro j l _
    rw [length] at l
    rw [toggle,Assignment.ofFn_get _ l,ite_eq_right (ne_of_gt l)]
    exact b j l

theorem by_digits {m : W → ℕ} {f : W → ℕ → Bool} (h : UnaryFn m)
    (u : FPPred (fun z => f (pairFst z) (pairSnd z).length=true)) :
    (fun z => Assignment.ofFn (m z) (f z))∈FP := by
  apply bitwise_mem_FP h.mem_FP u.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  cases f z i <;> decide
theorem toggle_fp {f : W → W} {g : W → ℕ} (h : f∈FP) (q : UnaryFn g) :
    (fun z => toggle (f z) (g z))∈FP := by
  apply by_digits (UnaryFn.length h)
  have b : FPPred (fun z => Assignment.get (f (pairFst z)) (pairSnd z).length=true) :=
    FPPred.getBit (mem_FP_comp pairFst_mem_FP h) UnaryFn.index
  have t := FPPred.eq (q.comp pairFst_mem_FP) UnaryFn.index
  refine ((t.and b.not).or (t.not.and b)).of_iff fun z => ?_
  by_cases j : g (pairFst z)=(pairSnd z).length <;> simp [j]
theorem nearby_fp {f : W → W} {Q : W → W → Prop} (h : f∈FP)
    (v : ∀ A B : W → W, A∈FP → B∈FP → FPPred (fun z => Q (A z) (B z)))
    (r : ℕ) : FPPred (fun z => nearby (Q z) r (f z)) := by
  have t (k : ℕ) (A B : W → W) (g : A∈FP) (b : B∈FP) :
      FPPred (fun z => nearby (Q (A z)) k (B z)) := by
    induction k generalizing A B with
    | zero => exact v A B g b
    | succ k ih =>
      have m := ih _ _ (mem_FP_comp pairFst_mem_FP g)
        (toggle_fp (mem_FP_comp pairFst_mem_FP b) UnaryFn.index)
      refine (FPPred.exists_lt ((UnaryFn.length b).add (UnaryFn.const 1)) m).of_iff fun z => ?_
      simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,nearby]
  exact t r id f id_mem_FP h

end
end KnotRoundTrip.Next.Fourth
