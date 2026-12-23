import OwnCubeMiddleBits

/-! An actual finite set of returned byte strings, counting each
distinct string once no matter how many requests returned it.
Correctness is needed only on true Q inputs. -/
namespace CoastlineQ.Own.Cube.Hull
open Complexity Complexity.TM
open KnotRoundTrip.Next
open Band
open scoped Classical
noncomputable section

variable {k n m : ℕ} {A : TM k} {F : Bits → Bits}

def evens (n : ℕ) :=
  (Finset.univ : Finset (Fin n → Bool)).filter (fun x => Twins.parity (List.ofFn x)=false)

def fill (x : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons (Twins.parity (List.ofFn x)) x

theorem even_size (n : ℕ) : 2^n≤(evens (n+1)).card := by
  have inj : Function.Injective (@fill n) := by
    intro x y e
    funext i
    simpa only [fill,Fin.cons_succ] using congrFun e i.succ
  have sub : Finset.univ.image (@fill n) ⊆ evens (n+1) := by
    intro y h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [fill,List.ofFn_succ,Twins.parity]
    simp only [Fin.cons_zero,Fin.cons_succ]
    cases Twins.parity (List.ofFn x) <;> rfl
  have count := Finset.card_le_card sub
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] using count

def Honest (F : Bits → Bits) := ∀ p∈Shore.Q, Bare.Valid p (F p)
def menu (A : TM k) (n : ℕ) (F : Bits → Bits) :=
  (evens n).image (fun x => F (Cylinder.code A (List.ofFn x)))

theorem selections (test : TestAt A n) (correct : Honest F) :
    evens n ⊆ (menu A n F).biUnion (fun c => group (holds A c) n []) := by
  intro x m
  obtain ⟨⟨d,eq⟩,ans⟩ := test (List.ofFn x) List.length_ofFn
  have good := correct _ (ans.mpr (Finset.mem_filter.mp m).2)
  refine Finset.mem_biUnion.mpr ⟨F (Cylinder.code A (List.ofFn x)),
    Finset.mem_image_of_mem _ m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [text,List.append_nil,tag A eq,eq]
  exact good

theorem cost (test : TestAt A (2*m)) (correct : Honest F) (pos : 0<m)
    (bound : ∀ c, (group (holds A c) (2*m) []).card≤4*2^m) :
    2^m ≤ 8*(menu A (2*m) F).card := by
  let S := menu A (2*m) F
  have upper : (evens (2*m)).card ≤ S.card*(4*2^m) :=
    (Finset.card_le_card (selections test correct)).trans
      (Finset.card_biUnion_le_card_mul _ _ _ (fun c _ => bound c))
  have low : 2^(2*m-1)≤(evens (2*m)).card := by
    have b := even_size (2*m-1)
    rwa [Nat.sub_add_cancel (show 1≤2*m by omega)] at b
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos m)
  rw [←pow_add,←two_mul]
  calc
    2^(2*m) = 2^(2*m-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    _ ≤ S.card*(4*2^m)*2 := Nat.mul_le_mul_right _ (low.trans upper)
    _ = 8*S.card*2^m := by ring

end
end CoastlineQ.Own.Cube.Hull
#print axioms CoastlineQ.Own.Cube.Hull.cost
