import ArmFast

/-! The price on every branch and a sharp distinction between
information forced by the raw addresses and by genuine positive
tickets. Rank information is an optional control. The no-information
experiment is an actual uniform decision predicate on (1^n,a). -/
namespace KnotRoundTrip.Next.Arms
open Complexity BarrierRoundTrip Finset
open Stars (W)
open Thread (Built Public)
open Fan (Block)
open scoped Classical
noncomputable section
variable {n : ℕ} {g : W → W}

theorem unique_support (n : ℕ) : Function.Injective (@support n) := by
  intro u v e
  funext i
  exact Bool.eq_iff_iff.mpr (by
    have h : i∈support u ↔ i∈support v := by rw [e]
    simpa [support] using h)

theorem all_subsets (v : Block n) :
    (accepted single v).image support=(support v).powerset := by
  ext U
  rw [mem_image,mem_powerset]
  constructor
  · rintro ⟨w,t,rfl⟩
    exact (mem_filter.mp t).2
  intro h
  let w : Block n := fun i => decide (i∈U)
  have e : support w=U := by ext;simp [support,w]
  exact ⟨w,mem_filter.mpr ⟨by simp [pool,single],
    by rw [below,e];exact h⟩,e⟩

def direct (n : ℕ) (_ : Unit) := blind (List.replicate n true)
def counted (n : ℕ) (r : Fin (n+1)) :=
  tagged (pair (List.replicate n true) (List.replicate r.val true))

theorem closed_form (b : ∀ x, Built x (g x)) (n : ℕ) :
    Public blind ∧ safe g (@single n) (direct n) ∧
    ∀ v : Block n, raw g single (direct n) v+1=2^(n+1) ∧
      cost g single (direct n) v+1=2^(levels v+1) := by
  have e : direct n = optimum (@single n) := by
    funext v;cases v;exact blind_exact n
  rw [e]
  refine ⟨public_blind,honest b _,fun v => ?_⟩
  have counts := formula b single v
  have l : pool single v=univ := by ext;simp [pool,single]
  have r := congrArg Finset.card (all_subsets v)
  rw [card_image_of_injective _ (unique_support n),card_powerset] at r
  rw [l,card_univ,card,r] at counts
  rw [pow_succ',pow_succ' _ (levels v)]
  exact counts

theorem exposed (b : ∀ x, Built x (g x)) (n : ℕ) :
    Public tagged ∧ safe g (@rank n) (counted n) ∧
    ∀ v : Block n, cost g rank (counted n) v=1 := by
  have e : counted n = optimum (@rank n) := funext (tag_exact n)
  rw [e]
  refine ⟨public_tagged,honest b _,fun v => ?_⟩
  have t := (formula b rank v).2
  obtain ⟨F,u,p⟩ := (reached b n).2
  have l := (minimum b u v).2
  rw [p] at l
  have z : 1≤cost g rank (optimum rank) v := by
    rw [cost,Plain.amount (b (panel v))];omega
  omega

theorem disparity (b : ∀ x, Built x (g x)) (n : ℕ) :
    Public blind ∧ Public tagged ∧
    (∀ v : Block n, (panel v).length=Fan.longSize n ∧
      SAT.ThreeSAT.Witness (panel v) [] ∧
      raw g single (direct n) v+1=2^(n+1) ∧ cost g single (direct n) v+1=2^(levels v+1) ∧
      cost g rank (counted n) v=1) ∧
    (∀ C : Type, ∀ [Fintype C], ∀ f : Block n → C, ∀ D, safe g f D →
      ((∀ v, raw g f D v=1) → 2^n≤Fintype.card C) ∧
      ((∀ v, cost g f D v=1) → n+1≤Fintype.card C)) := by
  obtain ⟨p,_,h⟩ := closed_form b n
  obtain ⟨q,_,t⟩ := exposed b n
  exact ⟨p,q,fun v => ⟨Fan.long _,positive v,(h v).1,(h v).2,t v⟩,
    fun _ _ _ _ s => thresholds b s⟩
end
end KnotRoundTrip.Next.Arms
