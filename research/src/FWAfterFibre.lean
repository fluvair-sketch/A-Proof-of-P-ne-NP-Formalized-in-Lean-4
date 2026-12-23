import FWLoopEnd

/-! A single paid side is silent on a large set of even vectors.
The same vectors have a prescribed zero coordinate and zero cut parity.
All cardinality estimates below are for mathematical sets. -/
namespace FinalWeave.AfterFibre
open PNP.Replay (Book Slot Accurate)
open Paid (Vec signal)
open Mask (F mass)
open StopParity (part)
open scoped Classical
noncomputable section

variable {E q : ℕ} {L R : Type} [AddCommGroup L] [AddCommGroup R]

abbrev Marks := F × F × F

def stamp (a : Slot E) (U : Finset (Slot E)) (v : Vec E) : Marks :=
  (mass v,v a,part U v)

def zeroSet (D : Vec E →+ L) (a : Slot E) (U : Finset (Slot E)) : Finset (Vec E) :=
  Finset.univ.filter (fun v => D v=0 ∧ mass v=0 ∧ v a=0 ∧ part U v=0)

theorem inside (D : Vec E →+ L) (a : Slot E) (U : Finset (Slot E)) (v : Vec E) :
    v ∈ zeroSet D a U ↔ D v=0 ∧ mass v=0 ∧ v a=0 ∧ part U v=0 := by
  simp only [zeroSet,Finset.mem_filter,Finset.mem_univ,true_and]

theorem live (D : Vec E →+ L) (a : Slot E) (U : Finset (Slot E)) :
    0 < (zeroSet D a U).card := by
  apply Finset.card_pos.mpr
  exact ⟨0,(inside D a U _).mpr (by simp [mass,part])⟩

/-- Retain the three marks and the offset from one representative
of the joint signal/mark fibre. The offset belongs to the zero fibre. -/
theorem supplement (D : Vec E →+ L) (a : Slot E) (U : Finset (Slot E)) :
    ∃ t : Vec E → Marks × ↥(zeroSet D a U),
      ∀ x y, D x = D y → t x = t y → x=y := by
  let key := fun v => (D v,stamp a U v)
  have chooseRep (v : L × Marks) : ∃ r, (∃ x, key x=v) → key r=v := by
    by_cases hit : ∃ x, key x=v
    · obtain ⟨x,h⟩ := hit
      exact ⟨x,fun _ => h⟩
    exact ⟨0,fun q => (hit q).elim⟩
  choose rep law using chooseRep
  have member (v : Vec E) : v - rep (key v) ∈ zeroSet D a U := by
    obtain ⟨hd,he⟩ := Prod.mk.inj (law (key v) ⟨v,rfl⟩)
    obtain ⟨hm,hr⟩ := Prod.mk.inj he
    obtain ⟨ha,hp⟩ := Prod.mk.inj hr
    refine (inside ..).mpr ⟨by rw [map_sub,hd,sub_self],?_,?_,?_⟩
    · rw [mass,show (∑ i, (v-rep (key v)) i) =
          mass v - mass (rep (key v)) from Finset.sum_sub_distrib v (rep (key v)),hm,sub_self]
    · rw [Pi.sub_apply,ha,sub_self]
    · rw [part,show (∑ i ∈ U, (v-rep (key v)) i) =
          part U v - part U (rep (key v)) from Finset.sum_sub_distrib v (rep (key v)),hp,sub_self]
  refine ⟨fun v => (stamp a U v,⟨_,member v⟩),fun x y eq same => ?_⟩
  have keyeq : key x=key y := Prod.ext eq (congrArg Prod.fst same)
  have delta : x - rep (key x) = y - rep (key y) :=
    congrArg Subtype.val (congrArg Prod.snd same)
  rw [keyeq] at delta
  exact sub_left_injective delta

theorem size (A : Vec E →+ L) (B : Vec E →+ R) (cross : Angle.Cross A B)
    (a : Slot E) (U : Finset (Slot E)) :
    2^(2^E) ≤ (8 * (zeroSet A a U).card) * (8 * (zeroSet B a U).card) := by
  obtain ⟨x,X⟩ := supplement A a U
  obtain ⟨y,Y⟩ := supplement B a U
  have raw := LoopCount.product_bound A B cross x y X Y
  simpa [Vec,Slot,Marks,F,Fintype.card_prod,ZMod.card] using raw

theorem side {m p q : ℕ} (positive : 0 < p) (big : 2^m ≤ (8*p)*(8*q)) :
    2^(m/2-3) ≤ p ∨ 2^(m/2-3) ≤ q := by
  by_cases small : m/2≤3
  · exact Or.inl (by rw [Nat.sub_eq_zero_of_le small,pow_zero];exact positive)
  have scale : 8*2^(m/2-3) = 2^(m/2) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.add_sub_of_le (show 3≤m/2 by omega)]
  by_contra! low
  have up := Nat.mul_lt_mul_of_pos_left low.1 (show 0<8 by decide)
  have right := Nat.mul_lt_mul_of_pos_left low.2 (show 0<8 by decide)
  rw [scale] at up right
  have less := Nat.mul_lt_mul_of_lt_of_lt up right
  rw [←pow_add] at less
  exact (big.trans_lt less).not_ge (Nat.pow_le_pow_right (by decide) (by omega))

theorem large (w : Book E) (a : Slot E) (U : Finset (Slot E))
    (pos : 0<E) (bits : 4*E≤q) (ok : Accurate w q) (cheap : w.total q≤q*2^E) :
    ∃ S : Finset (Paid.Vec E), 2^(2^E/2-3) ≤ S.card ∧
      (∀ v∈S, Mask.mass v=0 ∧ v a=0 ∧ StopParity.part U v=0) ∧
      ((∀ v∈S, Paid.signal w.first v=0) ∨ (∀ v∈S, Paid.signal w.second v=0)) := by
  have cross := Paid.book_cross w pos bits ok
    (le_antisymm cheap (PNP.Replay.total_lower w pos bits ok))
  rcases side (live (signal w.first) a U) (size _ _ cross a U) with low|low
  · exact ⟨_,low,fun v h => ((inside _ _ _ v).mp h).2,
      Or.inl (fun v h => ((inside _ _ _ v).mp h).1)⟩
  exact ⟨_,low,fun v h => ((inside _ _ _ v).mp h).2,
    Or.inr (fun v h => ((inside _ _ _ v).mp h).1)⟩

end
end FinalWeave.AfterFibre
#print axioms FinalWeave.AfterFibre.large
