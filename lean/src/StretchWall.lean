import StretchStair

/-! At one literal self packet a mod-two cycle in the original
induced row complex has a finite first filling cost. Increasing
the guard budget changes the complex. No rows are changed. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open Complexity.CircuitCode
open Coast.Native (Bits Negative within)
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant
open Verdict (pack rule cutoff probe)
variable {D : TM k} {P : Packet} {pad L : ℕ} {i : Key P.D.toTM} {C : RawCircuit}

open Finset
variable {p : Bits} {S T : Finset Bits}
def available (p : Bits) (b : ℕ) (S : Finset Bits) :=
  ∃ c : Bits, c.length≤b ∧ holds p c S
def allowed (p : Bits) (b : ℕ) (S : Finset Bits) (j : ℕ) (F : Family) :=
  ∀ T∈F, T⊆S ∧ T.card=j ∧ available p b T

def fills (p : Bits) (b : ℕ) (S : Finset Bits) :=
  ∃ F, allowed p b S S.card F ∧ modTwo S (S.card-1) F=wall S

theorem top_boundary (S : Finset Bits) (h : S.Nonempty) : modTwo S (S.card-1) {S}=wall S := by
  · ext T
    rw [modTwo,mem_filter,mem_powerset,wall,mem_image]
    constructor
    · rintro ⟨a,k,_⟩
      have e : ¬S⊆T := by
        intro g;have := card_le_card g;have := card_pos.mpr h;omega
      obtain ⟨r,u,t⟩ := Finset.not_subset.mp e
      refine ⟨r,u,?_⟩
      have l : T⊆S.erase r := fun x v => mem_erase.mpr ⟨fun f => t (f ▸ v),a v⟩
      exact (eq_of_subset_of_card_le l (by rw [card_erase_of_mem u,k])).symm
    rintro ⟨r,u,rfl⟩
    refine ⟨erase_subset _ _,card_erase_of_mem u,?_⟩
    rw [Finset.filter_singleton,ite_eq_left (erase_subset _ _),card_singleton]

theorem only_top (h : S.Nonempty) :
    fills p b S ↔ available p b S := by
  constructor
  · rintro ⟨F,l,v⟩
    have t : F.Nonempty := by
      by_contra! e
      rw [e] at v
      exact (face_size h).ne_empty (by rw [←v];simp [modTwo])
    obtain ⟨T,u⟩ := t
    obtain ⟨r,s,g⟩ := l _ u
    rw [←eq_of_subset_of_card_le r s.ge]
    exact g
  intro v
  exact ⟨{S},fun x e => by rw [mem_singleton.mp e];exact ⟨Subset.refl _,rfl,v⟩,top_boundary _ h⟩

def transition (p : Bits) (B : ℕ) (S : Finset Bits) :=
  Obstruction p S ∧ Shore.H p S (S.card-2) ∧
  ∃ d, p.length^3<d ∧ d≤p.length^B ∧ (∀ m, fills p m S ↔ d≤m) ∧
    ∃ c : Bits, c.length=d ∧ holds p c S

theorem finite_cost (h : Obstruction p S) (v : Shore.H p S (S.card-2))
    (e : p∈series b) : transition p b S := by
  have l : S.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.size)
  obtain ⟨_,c,g,t⟩ := (admitted _ _).mp e
  have top : available p (p.length^b) S :=
    ⟨c,g,fun r k => ((applies _ _ _).mp (t _ (h.rows _ k))).2⟩
  have room : ∃ m, available p m S := ⟨_,top⟩
  let d := Nat.find room
  have first : available p d S := Nat.find_spec room
  obtain ⟨w,k,z⟩ := first
  have minimal (m) (u : available p m S) : d≤m := Nat.find_min' _ u
  refine ⟨h,v,d,lt_of_not_ge ?_,minimal _ top,fun m => (only_top l).trans ?_,w,
    le_antisymm k (minimal _ ⟨w,le_rfl,z⟩),z⟩
  · intro cheap
    exact (h.missing S (Finset.Subset.refl _)).mp ⟨w,k.trans cheap,z⟩ rfl
  exact ⟨minimal m,fun g => ⟨w,k.trans g,z⟩⟩

end
end KnotRoundTrip.Next.Shore.Stretch
