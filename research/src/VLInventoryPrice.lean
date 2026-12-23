import VLInventoryTensor

/-! The two tensors are defined from local tests at fixed level k.
Their excess is the number of individual false positives, not the count
of witness encodings or the count of distinct report values.
-/
namespace VerifierLift.Inventory
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open LivePairs (Query yes view)
variable {k L : ℕ}

abbrev Row (L : ℕ) := ↥(domain L)
abbrev Col (L : ℕ) := Row L × ↥(words (L+1))

def self (L : ℕ) (i : Row L) (z : Col L) :=
  i.val=z.1.val ∧ Follow.Ext z.1.val z.2.val

def shared (k L : ℕ) (i : Row L) (z : Col L) :=
  view k i.val=view k z.1.val ∧ Follow.Ext z.1.val z.2.val

theorem local_bits (k : ℕ) {x a y b w : Word → Word}
    (hx : x∈FP) (ha : a∈FP) (hy : y∈FP) (hb : b∈FP) (hw : w∈FP) :
    FPPred (fun z => (x z,a z)=(y z,b z) ∧ Follow.Ext (y z,b z) (w z)) ∧
    FPPred (fun z => view k (x z,a z)=view k (y z,b z) ∧ Follow.Ext (y z,b z) (w z)) := by
  have ext := Board.ext_fp hy hb hw
  have same : FPPred (fun z => (x z,a z)=(y z,b z)) :=
    ((Board.eq_fp hx hy).and (Board.eq_fp ha hb)).of_iff (fun _ => by simp)
  exact ⟨same.and ext,(Board.sig_fp k (mem_FP_pair hx ha) (mem_FP_pair hy hb)).and ext⟩

theorem yes_iff (i : Row L) : yes i.val ↔ ∃ w : ↥(words (L+1)), Follow.Ext i.val w.val := by
  constructor
  · rintro ⟨w,h,p⟩
    have c := SAT.ThreeSAT.witness_length_le _ _ h
    have d := (member.mp i.property).1
    exact ⟨⟨w,letters.mpr (by omega)⟩,h,p⟩
  · rintro ⟨w,h,p⟩
    exact ⟨w.val,h,p⟩

theorem native (i : Row L) : (∃ z, self L i z) ↔ i.val∈positive L := by
  rw [on,and_iff_right i.property,yes_iff]
  constructor
  · rintro ⟨⟨j,w⟩,eq,h⟩
    have e : i.val=j.val := eq
    exact ⟨w,e.symm ▸ h⟩
  · rintro ⟨w,h⟩
    exact ⟨(i,w),rfl,h⟩

theorem merged (k : ℕ) (i : Row L) : (∃ z, shared k L i z) ↔ i.val∈enlarged k L := by
  rw [enlarged_iff,and_iff_right i.property]
  constructor
  · rintro ⟨⟨j,w⟩,eq,h⟩
    exact ⟨j.val,on.mpr ⟨j.property,(yes_iff j).mpr ⟨w,h⟩⟩,eq⟩
  · rintro ⟨j,v,eq⟩
    let p : Row L := ⟨j,(on.mp v).1⟩
    obtain ⟨w,h⟩ := (yes_iff p).mp (on.mp v).2
    exact ⟨(p,w),eq,h⟩

theorem counted (V : Row L → Col L → Prop) (S : Finset Query) (sub : S⊆domain L)
    (test : ∀ i : Row L, (∃ z, V i z) ↔ i.val∈S) :
    (liveRows V).card=S.card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i h
    exact (test i).mp (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro j h
    let i : Row L := ⟨j,sub h⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(test i).mpr h⟩,rfl⟩

def baseCost (L : ℕ) := dim (Row L) (Col L)+(positive L).card
def first (L : ℕ) := tensor (self L)
def second (k L : ℕ) := tensor (shared k L)

theorem values (k L : ℕ) :
    IsLeast {r | Width (first L) r} (baseCost L) ∧
    IsLeast {r | Width (second k L) r} (baseCost L+defect k L) ∧
    ∀ q, Lattice.Safe (dim (Row L) (Col L)) 1 q →
      IsLeast {r | Pay (first L) q r} (q*baseCost L) ∧
      IsLeast {r | Pay (second k L) q r} (q*baseCost L + q*defect k L) := by
  have s := exact_counts (self L)
  have a := exact_counts (shared k L)
  have u := counted (self L) (positive L) (Finset.filter_subset _ _) native
  have v := counted (shared k L) (enlarged k L) (Finset.filter_subset _ _) (merged k)
  rw [u] at s
  rw [v,size,← add_assoc] at a
  refine ⟨s.2.1,a.2.1,fun q hq => ⟨s.2.2 q hq,?_⟩⟩
  rw [← Nat.mul_add]
  exact a.2.2 q hq

end
end VerifierLift.Inventory
