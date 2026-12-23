import VLLocalDual
import VLLocalMargin

/-!
A fixed level has a fixed number of input fields. Repeated rows are
allowed for padding. The checks never use a negative label or a
putative decoder. This is the third port of a single 19-by-19 tensor.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open LivePairs (Query view)
open Inventory (domain defect words letters Row)
variable {k L : ℕ} {T : Finset Query} {u : Query} {w : List Bool}

abbrev Key (k : ℕ) := Fin (capacity k)
abbrev Packet (k L : ℕ) := (Key k → Row L) × Row L × ↥(words (L+1))

def check (k : ℕ) (q : Key k → Query) (u : Query) (w : List Bool) :=
  Follow.Ext u w ∧ (∃ i, view k (q i)=view k u) ∧
  (∀ i j, view k (q i)=view k (q j) → q i=q j) ∧
  (∀ i, usable (q i)) ∧
  (∀ i, 0<height (q i) → ∀ b, ∃ j,
    view k (q j)=view k (next (q i) b) ∧ height (q j)<height (q i))

def accepts (k L : ℕ) (p : Packet k L) := check k (fun i => (p.1 i).val) p.2.1.val p.2.2.val

theorem arrange (p : Plan k L T) (mem : u∈T) :
    ∃ q : Key k → Row L, ∀ v, v∈T ↔ ∃ i, (q i).val=v := by
  let e := Fintype.equivFin ↥T
  let q : Key k → ↥T := fun i =>
    if h : i.val<Fintype.card ↥T then e.symm ⟨i.val,h⟩ else ⟨u,mem⟩
  refine ⟨fun i => ⟨(q i).val,p.contained (q i).property⟩,fun v => ⟨fun h => ?_,?_⟩⟩
  · let v' : ↥T := ⟨v,h⟩
    have le : Fintype.card ↥T ≤ capacity k := (Fintype.card_coe T).trans_le p.limit
    let i : Key k := ⟨(e v').val,(e v').isLt.trans_le le⟩
    refine ⟨i,?_⟩
    have a : q i=v' := by
      rw [show q i=e.symm (e v') from dif_pos (e v').isLt,e.symm_apply_apply]
    exact congrArg Subtype.val a
  · rintro ⟨i,rfl⟩;exact (q i).property

theorem packet (a : Seal k L T u w) : ∃ p : Packet k L, accepts k L p := by
  obtain ⟨plan,mem,ok,v,b,eq⟩ := a
  obtain ⟨q,hq⟩ := arrange plan b
  have wlen : w∈words (L+1) := letters.mpr
    ((Complexity.SAT.ThreeSAT.witness_length_le _ _ ok.1).trans
      (Nat.succ_le_succ (Inventory.member.mp mem).1))
  have inT (i : Key k) : (q i).val∈T := (hq _).mpr ⟨i,rfl⟩
  refine ⟨(q,⟨u,mem⟩,⟨w,wlen⟩),ok,?_,fun i j => plan.distinct (inT i) (inT j),
    fun i => plan.localRows _ (inT i),?_⟩
  · obtain ⟨i,rfl⟩ := (hq _).mp b
    exact ⟨i,eq⟩
  · intro i a b
    obtain ⟨v,m,e,t⟩ := plan.arcs _ (inT i) a b
    obtain ⟨j,rfl⟩ := (hq _).mp m
    exact ⟨j,e,t⟩

theorem into_plan (p : Packet k L) (ok : accepts k L p) :
    ∃ T, Seal k L T p.2.1.val p.2.2.val := by
  obtain ⟨z,⟨i,e⟩,same,rows,arcs⟩ := ok
  let T := Finset.univ.image (fun j => (p.1 j).val)
  have mem (i : Key k) : (p.1 i).val∈T := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨T,⟨?_,?_,?_,?_⟩,p.2.1.property,z,_,mem i,e⟩
  · intro a h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact (p.1 j).property
  · intro a h b g eq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp g
    exact same j l eq
  · intro a h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact rows j
  · intro a h t b
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,r⟩ := arcs j t b
    exact ⟨_,mem l,r⟩

theorem packet_iff (k L : ℕ) : (∃ p, accepts k L p) ↔ 0<defect k L := by
  constructor
  · rintro ⟨p,ok⟩
    obtain ⟨_,a⟩ := into_plan p ok
    exact a.sound
  · intro h
    obtain ⟨T,u,w,m⟩ := exhibit h
    exact packet m

end
end VerifierLift.Local
