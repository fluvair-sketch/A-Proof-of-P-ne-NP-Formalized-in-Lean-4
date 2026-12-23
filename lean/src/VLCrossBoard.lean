import VLCrossProduct
import VLLocalLimit

/-!
The two indices are independent raw formula and prefix choices, each
of size 2^n. Every word is the encoding of a legal satisfiable formula.
A diagonal match at a different prefix is a genuine negative row.
-/
namespace VerifierLift.Cross
noncomputable section
open scoped Classical
open Complexity Complexity.SAT PNP.TriangleSimulation
open LivePairs (Query view yes)
open DefectTensor (Axis)
open Public (source size length)
variable {n k L : ℕ}

def pairAt (s t : Axis n) : Query := (source true s, source true t)
def tape (n : ℕ) (s t : Axis n) := pair (source true s) (source true t)

theorem recover {s t : Axis n} (e : source true s=source true t) : s=t := by
  have h := congrArg (Public.decode n) e
  rwa [Public.recover,Public.recover] at h

theorem board_inj (n : ℕ) : Function.Injective (fun z : Axis n × Axis n => pairAt z.1 z.2) := by
  intro a b e
  exact Prod.ext (recover (congrArg Prod.fst e)) (recover (congrArg Prod.snd e))

theorem labels (s t : Axis n) : yes (pairAt s t) ↔ t=s := by
  constructor
  · rintro ⟨w,h,z,rfl⟩
    have a := ((Public.witness _ _ _).mp h).2.2.2
    have eq : Public.decode n (source true t ++ z)=Public.decode n (source true t) := by
      funext i
      have le : 14*(i.val+1) < (source true t).length := by
        rw [length,size];omega
      rw [Public.decode,Public.decode,Assignment.get,Assignment.get,List.getElem?_append_left le]
    change Public.decode n (source true t ++ z)=s at a
    rwa [eq,Public.recover] at a
  · rintro rfl
    exact ⟨source true t,(Public.witness _ _ _).mpr
      ⟨by rw [length];omega,rfl,Public.first _ _,Public.recover _ _⟩,List.prefix_rfl⟩

theorem located (le : size n≤L) (s t : Axis n) : pairAt s t∈Inventory.domain L := by
  simp only [pairAt,Inventory.member,length,and_self,le]

def kept (cs : List Probe) (n : ℕ) :=
  (Finset.univ : Finset (Axis n × Axis n)).filter fun z =>
    report cs (tape n) z.1 z.2=report cs (tape n) z.1 z.1
def mixed (cs : List Probe) (n : ℕ) :=
  (kept cs n).filter fun z => z.2≠z.1

theorem same (cs : List Probe) (z : Axis n × Axis n) :
    z∈mixed cs n ↔ report cs (tape n) z.1 z.2=report cs (tape n) z.1 z.1 ∧ z.2≠z.1 := by
  simp [mixed,kept]

theorem to_inventory (le : size n≤L) :
    (mixed (inventory k) n).card ≤ Inventory.defect k L := by
  let f := fun z : Axis n × Axis n => pairAt z.1 z.2
  have sub : (mixed (inventory k) n).image f ⊆ Inventory.missed k L := by
    intro u h
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨eq,ne⟩ := (same _ _).mp mem
    exact Inventory.wrong.mpr ⟨located le _ _,mt (labels a b).mp ne,pairAt a a,
      Inventory.on.mpr ⟨located le _ _,(labels _ _).mpr rfl⟩,eq⟩
  have c := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (board_inj _)] at c

theorem card (n : ℕ) : Fintype.card (Axis n)=2^n := by simp [Axis]

theorem support_eq (cs : List Probe) (n : ℕ) :
    support (mask (report cs (tape n))) = 2^n+(mixed cs n).card := by
  let r := report cs (tape n)
  have whole : support (mask r)=(kept cs n).card := by
    unfold support degree neighbors kept
    simp only [Finset.card_filter,Fintype.sum_prod_type,mask,Matrix.of_apply,ne_eq,
      ite_eq_right_iff,one_ne_zero,imp_false,not_not,r]
  let line : Axis n → Axis n × Axis n := fun a => (a,a)
  let D := Finset.univ.image line
  have sub : D⊆kept cs n := by
    rintro x h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have off : mixed cs n=kept cs n\D := by
    ext z
    have e : z∈D ↔ z.2=z.1 := by
      constructor
      · intro a;obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp a;rfl
      · intro a;exact Finset.mem_image.mpr ⟨z.1,Finset.mem_univ _,Prod.ext rfl a.symm⟩
    simp only [mixed, Finset.mem_filter,Finset.mem_sdiff,e]
  have c : D.card=2^n := by
    rw [Finset.card_image_of_injective _ (show Function.Injective line from
      fun _ _ h => congrArg Prod.fst h),Finset.card_univ,card]
  change support (mask r)=_
  rw [whole,off,Finset.card_sdiff_of_subset sub]
  have h := Finset.card_le_card sub
  omega

theorem trade (cs : List Probe) (n : ℕ) :
    (2^n)^2 ≤ (2^n+(mixed cs n).card)*cost cs (tape n) := by
  have h := diagonal cs (tape n)
  rwa [card,support_eq] at h

theorem necessary (k n L : ℕ) (le : size n≤L) :
    (2^n)^2 ≤ (2^n+Inventory.defect k L)*cost (inventory k) (tape n) :=
  (trade _ _).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (to_inventory le) _))

theorem forces (lo : cost (inventory k) (tape n) < 2^n) (le : size n≤L) :
    Local.High k L := by
  rw [Local.high]
  by_contra! zero
  have h := necessary k n L le
  rw [Nat.eq_zero_of_le_zero zero,add_zero,pow_two] at h
  exact not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left lo (by positivity))

end
end VerifierLift.Cross
