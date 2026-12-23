import VLDiagonal
import VLLayouts
import VLSeven

/-!
A uniform precision condition for the whole four-way tensor. Use the
actual total row/column amplification, including both reference
subtractions. The empty source length is handled by the three-port
test instead of a nonexistent empty row.
-/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Complexity Complexity.SAT Finset
open DefectTensor (Axis)
open Tables (Index)
open Batch (Four Charged)
variable {L s q : ℕ}

theorem uses_bound (hs : L ≤ s^2) {φ : CNF} (e : φ.encode.length=L) :
    (Area.used φ).card ≤ s := by
  have a := Area.area φ
  rw [e] at a
  by_contra! no
  exact (not_lt_of_ge (a.trans hs)) (Nat.pow_lt_pow_left no (by decide))

theorem row_mass (hs : L ≤ s^2) (i : Out L) :
    (rowObs i).mass ≤ 2^(1+s+L/14) := by
  rcases i with a|a
  · change 1 ≤ 2^_
    exact Nat.one_le_pow _ _ (by decide)
  · change (A a).mass + (A a).mass ≤ _
    obtain ⟨legal,e,_⟩ := layout a
    have u := uses_bound hs e
    have l := root_card_bound legal e
    have small : (Area.used (baseFormula a) \ a.val).card ≤ s :=
      (Finset.card_le_card sdiff_subset).trans u
    rw [A,source_mass,← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem col_mass (hs : L ≤ s^2) (j : Out L) :
    (colObs j).mass ≤ 2^(1+s) := by
  rcases j with b|b
  · change 1 ≤ 2^_
    exact Nat.one_le_pow _ _ (by decide)
  · change (B b).mass + (B b).mass ≤ _
    obtain ⟨_,e,sub⟩ := layout b
    have bound := (Finset.card_le_card sub).trans (uses_bound hs e)
    rw [B_mass,← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- No hidden asymptotic assumption about precision. -/
def Enough (L s q : ℕ) :=
  L ≤ s^2 ∧ 2 * dimension L * 2^(2+2*s+L/14) ≤ 2^q

theorem safe (h : Enough L s q) : (test L).Safe q := by
  intro i j
  change 2*Fintype.card (Out L)*(colObs j).mass*(rowObs i).mass ≤ _
  rw [out_card,mul_assoc]
  have b := Nat.mul_le_mul (col_mass h.1 j) (row_mass h.1 i)
  rw [← pow_add,show 1+s+(1+s+L/14) = 2+2*s+L/14 by omega] at b
  exact (Nat.mul_le_mul_left _ b).trans h.2

theorem dim_zero : dimension 0 = 20 := by
  have eq : faces 0 = {∅} := by
    ext t
    rw [mem_faces,mem_singleton]
    constructor
    · rintro ⟨φ,_,len,sub⟩
      have le := Finset.card_le_card sub
      have h := uses_bound (s:=0) (by decide) len
      exact card_eq_zero.mp (by omega)
    · rintro rfl
      exact ⟨[],by simp,rfl,empty_subset _⟩
  rw [dimension,eq,card_singleton]

def emptySource : Axis 0 := fun i => Fin.elim0 i

def emptyWitness (w : Index 0) := ThreeSAT.Witness (List.ofFn emptySource) w.val

theorem dim_empty : optimum emptyWitness = 20 := by
  have e : List.ofFn emptySource = [] := by simp
  have yes : ∃ w, emptyWitness w := by
    let a : Index 0 := ⟨[],mem_keySet.mpr ⟨by simp,trivial⟩⟩
    refine ⟨a,?_⟩
    unfold emptyWitness
    rw [e]
    exact ⟨⟨[],rfl,by change 0 ≤ _;omega,rfl⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff []).mpr (by simp)⟩
  rw [optimum,flag,ite_eq_left yes]

theorem exact_rank (L : ℕ) : IsLeast {r | Four (full L) r} (dimension L) := by
  cases L with
  | succ n => exact rank (by omega)
  | zero =>
    refine ⟨(upper 0).1,fun r h => ?_⟩
    have one : Width (tensor emptyWitness) r :=
      (forget h).pullback (fun z => (emptySource,z))
    rw [dim_zero,← dim_empty]
    exact (exact_CP _).2 one

theorem exact_cost (h : Enough L s q) (hq : 7 ≤ q) :
    IsLeast (costs L q) (q*dimension L) := by
  cases L with
  | succ n => exact price (by omega) (safe h)
  | zero =>
    refine ⟨⟨_,_,(upper 0).2 q,by rw [dimension,Nat.mul_add]⟩,?_⟩
    rintro _ ⟨a,b,⟨p,acc,l,r,_,_⟩,rfl⟩
    let z : Choice (Index 0) → Axis 0 × Choice (Index 0) := fun w => (emptySource,w)
    have ok : Pay (tensor emptyWitness) q (a+b) := by
      obtain ⟨precise,f,g,_,_⟩ := p.keeps z acc
      exact ⟨p.pullback z,precise,congrArg₂ Nat.add (f.trans l) (g.trans r)⟩
    rw [dim_zero,← dim_empty]
    exact (seven _ hq).2 ok

theorem both (h : Enough L s q) (hq : 7 ≤ q) :
    ∀ V ∈ ({ThreeSAT.Witness,Range.R} : Set (Source.Word → Source.Word → Prop)),
    IsLeast {r | Four (Batch.panel L V) r} (dimension L) ∧
    Charged (Batch.panel L V) q (q*19) (q*(faces L).card) ∧
    ∀ a b, Charged (Batch.panel L V) q a b → q*dimension L ≤ a+b := by
  intro V mem
  have same : (∀ r, Four (Batch.panel L V) r ↔ Four (full L) r) ∧
      (∀ a b, Charged (Batch.panel L V) q a b ↔ Charged (full L) q a b) := by
    rcases mem with rfl|e
    · exact ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    · have eq : V = Range.R := e
      subst V
      exact ⟨fun r => ((Batch.simultaneous L).1 r).symm,
        fun a b => ((Batch.simultaneous L).2 q a b).symm⟩
  exact ⟨⟨(same.1 _).mpr (exact_rank L).1,
     fun _ f => (exact_rank L).2 ((same.1 _).mp f)⟩,
    (same.2 _ _).mpr ((upper L).2 q),
    fun a b f => (exact_cost h hq).2 ⟨a,b,(same.2 _ _).mp f,rfl⟩⟩

end
end VerifierLift.Zeta
