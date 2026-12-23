import ResidueFailure

/-! The free column is parameterized by one rectangle at each input
length. Varying the nth rectangle replaces exactly the appropriate
input/certificate pairs, without altering earlier or later rectangles. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

variable {n : ℕ}
abbrev Deck := ∀ n, Data n
def page (f : Deck) (v : W) := vary (fun _ => false) (pairFst v).length
    (f (pairFst v).length) v

theorem update (f : Deck) (y : Data n) :
    page (Function.update f n y)=vary (page f) n y := by
  funext v
  by_cases p : (pairFst v).length=n
  · subst n
    rw [page,Function.update_self,vary,vary]
    split
    · rfl
    rename_i j
    rw [page,vary,dite_eq_right j]
  have e : ¬(pairFst v∈Expo.widthSet n ∧ pairSnd v∈Expo.widthSet (4*n)) :=
    fun h => p (Expo.mem.mp h.1)
  conv_rhs => rw [vary,dite_eq_right e]
  rw [page,Function.update_of_ne p];rfl

def passes (U : BooleanOracle) (n : ℕ) (f : Deck) :=
  ripe n → hard n (close U (page f))

theorem narrow (U : BooleanOracle) (n : ℕ) (f : Deck) :
    2^(n+1)*(univ.filter fun y : Data n => ¬passes U n (Function.update f n y)).card
      ≤ Fintype.card (Data n) := by
  by_cases h : ripe n
  · have eq : (univ.filter fun y : Data n => ¬passes U n (Function.update f n y))
        =easy U (page f) n := by
      ext y
      rw [easy,mem_filter,mem_filter,passes,update,imp_iff_right h];rfl
    rw [eq]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : n+1≤n+3))).trans (rare U _ h)
  simp [passes,h]

def agrees (m : ℕ) (f g : Deck) := ∀ i < m, f i=g i

theorem same_column {f g : Deck} {m : ℕ} (a : agrees m f g) (q : z.length≤m) :
    close U (page f) z=close U (page g) z := by
  apply matching (m:=m) _ (by omega)
  intro v t
  rw [page,page,a _ ((pairFst_length_le _).trans_lt t)]

theorem read_same {n m : ℕ} {f g : Deck} (a : agrees m f g) (p : budget n≤m) (c x : W) :
    guess n (close U (page f)) c x=guess n (close U (page g)) c x := by
  rw [guess,guess]
  split
  · unfold run
    apply OracleControl.depends
    intro w h
    change w.length < 0 + min _ (budget n) at h
    exact same_column a (by omega)
  rfl

theorem hold {f g : Deck} (a : agrees (budget n+6*n+4) f g) :
    passes U n f ↔ passes U n g := by
  have e (i : Fin (R n)) : count (close U (page f)) (word n i)=
      count (close U (page g)) (word n i) := by
    rw [count,count]
    congr 1
    ext v
    rw [mem_filter,mem_filter]
    apply and_congr_right;intro t
    have l := Expo.mem.mp t
    rw [width] at l
    rw [openCell,openCell,same_column a (by simp only [List.length_cons,pair_length,width,l];omega)]
  have h (c) : failure n (close U (page f)) c=failure n (close U (page g)) c := by
    ext i
    rw [failure,failure,mem_filter,mem_filter,read_same (n:=n) a (by omega),odd,odd,e]
  simp only [passes,hard,h]

end
end KnotRoundTrip.Next.Residue
