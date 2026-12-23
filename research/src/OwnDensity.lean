import OwnCylinder
import OwnQualify

/-! A fixed-language lower bound at every sufficiently large
length. No global polynomial running-time promise on the machine. -/
namespace CoastlineQ.Own.Cylinder
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits words words_iff)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j)

def correct (z : Bits) (f : Cfg j A.Q) := (z∈Shore.Q ↔ f.output.cells 1=Γ.one)
def hard (K n : ℕ) (z : Bits) :=
  ∀ t f, A.reachesIn t (A.initCfg z) f → A.halted f → correct A z f →
    Size.width n<K*t*(n.size+1)

theorem pages (active : A.qstart≠A.qhalt) :
    ∃ K N H, 0<K ∧ ∀ pad≥H, N≤(Shore.page A pad).length →
      hard A K (Shore.page A pad).length (Shore.page A pad) := by
  obtain ⟨L,lower⟩ := Physical.lower A active
  obtain ⟨H,q⟩ := Qualify.local_run A
  refine ⟨ScaleBound.constant L,ScaleBound.threshold L,H,by unfold ScaleBound.constant;omega,
    fun pad large n t f r h ok => ?_⟩
  apply ScaleBound.unbounded n
  intro fast
  have real := q pad large t f fast r h ok
  exact lower ⟨pad,real⟩ t f r h

private theorem uniform (d : ℕ) (S : ℕ → Finset Bits) (page : ℕ → Bits)
    (R : ℕ → ℕ → Bits → Prop)
    (sizes : ∀ n, d≤n → S n⊆words n)
    (wide : ∀ H, ∃ N, ∀ n≥N, d≤n ∧ ∀ z∈S n, ∃ pad≥H, page pad=z)
    (paid : ∃ K N H, 0<K ∧ ∀ pad≥H, N≤(page pad).length → R K (page pad).length (page pad)) :
    ∃ K N, 0<K ∧ ∀ n≥N, d≤n ∧ ∀ z∈S n, R K n z := by
  obtain ⟨K,B,H,pos,lower⟩ := paid
  obtain ⟨U,g⟩ := wide H
  refine ⟨K,max U B,pos,fun n l => ?_⟩
  obtain ⟨b,k⟩ := max_le_iff.mp l
  obtain ⟨v,fill⟩ := g _ b
  refine ⟨v,fun z hit => ?_⟩
  have len := (words_iff n z).mp (sizes n v hit)
  obtain ⟨pad,work,rfl⟩ := fill z hit
  have v := lower pad work (k.trans_eq len.symm)
  rwa [len] at v

theorem all_words (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ n≥N, overhead A≤n ∧ ∀ z∈block A n, hard A K n z :=
  uniform (overhead A) (block A) (Shore.page A) (hard A)
    (fun n p => (fraction A n p).1) (each A) (pages A active)

def quick (K n : ℕ) (z : Bits) :=
  ∃ t f, A.reachesIn t (A.initCfg z) f ∧ A.halted f ∧ correct A z f ∧
    K*t*(n.size+1)≤Size.width n

def missed (K n : ℕ) := (words n).filter fun z => ¬quick A K n z

private theorem count_bad (d : ℕ) (S : ℕ → Finset Bits)
    (R : ℕ → ℕ → Bits → Prop) (bad : ℕ → ℕ → Finset Bits)
    (sz : ∀ n, d≤n → S n⊆words n ∧ (S n).card=2^(n-d) ∧ (S n).card*2^d=(words n).card)
    (fail : ∀ K n z, z∈words n → R K n z → z∈bad K n)
    (holds : ∃ K N, 0<K ∧ ∀ n≥N, d≤n ∧ ∀ z∈S n, R K n z) :
    ∃ K N, 0<K ∧ ∀ n≥N, (words n).card≤(bad K n).card*2^d := by
  obtain ⟨K,N,pos,h⟩ := holds
  refine ⟨K,N,pos,fun n l => ?_⟩
  obtain ⟨v,f⟩ := h n l
  obtain ⟨sub,_,count⟩ := sz n v
  have inc : S n⊆bad K n := fun z m => fail K n z (sub m) (f z m)
  exact count.symm.trans_le (Nat.mul_le_mul_right _ (Finset.card_le_card inc))

theorem dense (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ n≥N,
      (words n).card≤(missed A K n).card*2^(overhead A) := by
  refine count_bad (overhead A) (block A) (hard A) (missed A) (fraction A) ?_ (all_words A active)
  intro K n z m f
  apply Finset.mem_filter.mpr
  refine ⟨m,?_⟩
  rintro ⟨t,q,r,h,a,p⟩
  exact Nat.not_le_of_lt (f _ _ r h a) p

theorem alive {U : ℕ → ℕ} (h : A.DecidesInTime Shore.Q U) : A.qstart≠A.qhalt := by
  intro e
  obtain ⟨c,t,_,p,_,yes,no⟩ := h []
  cases p with
  | zero =>
    by_cases l : []∈Shore.Q
    · exact (by decide : Γ.blank≠Γ.one) (yes l)
    exact (by decide : Γ.blank≠Γ.zero) (no l)
  | step g _ => exact A.state_ne_qhalt_of_step g e

private theorem extract (d : ℕ) (S : ℕ → Finset Bits)
    (R : ℕ → ℕ → Bits → Prop)
    (sz : ∀ n, d≤n → S n⊆words n ∧ (S n).card=2^(n-d) ∧ (S n).card*2^d=(words n).card)
    (holds : ∃ K N, 0<K ∧ ∀ n≥N, d≤n ∧ ∀ z∈S n, R K n z) :
    ∃ K N, 0<K ∧ ∀ n≥N, ∃ z, z.length=n ∧ R K n z := by
  obtain ⟨K,N,pos,g⟩ := holds
  refine ⟨K,N,pos,fun n l => ?_⟩
  obtain ⟨p,cost⟩ := g _ l
  obtain ⟨sub,num,_⟩ := sz n p
  have someWord : (S n).Nonempty :=
    Finset.card_pos.mp ((Nat.two_pow_pos _).trans_eq num.symm)
  obtain ⟨z,m⟩ := someWord
  exact ⟨z,(words_iff _ _).mp (sub m),cost z m⟩

theorem bound {U : ℕ → ℕ} (h : A.DecidesInTime Shore.Q U) :
    ∃ K N, 0<K ∧ ∀ n≥N, Size.width n<K*U n*(n.size+1) := by
  obtain ⟨K,N,pos,g⟩ := extract (overhead A) (block A) (hard A) (fraction A)
    (all_words A (alive A h))
  refine ⟨K,N,pos,fun n l => ?_⟩
  obtain ⟨z,len,cost⟩ := g _ l
  obtain ⟨f,t,b,r,d,yes,no⟩ := h z
  have ok : correct A z f := by
    refine ⟨yes,fun ans => ?_⟩
    by_contra bad
    exact (by decide : Γ.one≠Γ.zero) (ans.symm.trans (no bad))
  rw [len] at b
  exact (cost t f r d ok).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))

end
end CoastlineQ.Own.Cylinder
#print axioms CoastlineQ.Own.Cylinder.pages
#print axioms CoastlineQ.Own.Cylinder.all_words
#print axioms CoastlineQ.Own.Cylinder.dense
#print axioms CoastlineQ.Own.Cylinder.bound
