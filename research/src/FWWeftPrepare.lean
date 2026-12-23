import FWWeftNative
import FWWeftShatter
import FWWeftFibre

/-! A fixed additional record (e.g. the complete boundary memory) can
    also be frozen unless it already has exponentially many values
    within a single common observation. -/
namespace FinalWeave.Weft
open Complexity Complexity.TM KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process stride)
open _root_.CoastlineQ.Own.Cube.Observation (cover visible)
open Feedback.Native (defend)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open QuantDirection (target)
open scoped Classical
noncomputable section
variable {p z : Bits} {n E K : ℕ} {m : Cube.Machines} {s : Supply}
    {P : Pairs p n} {T V : Finset Bits} {S U : Finset (Slot E)}

def budget (p : Bits) (n : ℕ) := (n/2-stride p)/2

def plentiful {Y : Type} (s : Supply) (m : Cube.Machines) (P : Pairs p n) (z : Bits)
    (view : Input n → Y) :=
  ∃ D : Finset (Input n), 2^(budget p n)<(D.image view).card ∧
    (∀ x∈D, ∀ y∈D, P.now m.D.fn x=P.now m.D.fn y ∧
      IndexSAT.report s P x []=IndexSAT.report s P y [] ∧
      Refund.view s P z x=Refund.view s P z y) ∧ Pairs.SameTail D (n/2)

private theorem reserve {M α : ℕ} (rates : Rates p K n) (pos : 0<K)
    (large : 400*K≤p.length) (size : M≤p.length^3) (letters : α≤p.length) :
    2*α + (budget p n + ((6*p.length+1)*M+1)) ≤ n/2-stride p := by
  let N := p.length
  have first : 2*α + ((6*N+1)*M+1) ≤ 10*N^4 := by
    have mid : (6*N+1)*M ≤ 7*N*N^3 := Nat.mul_le_mul (by omega) size
    rw [show 7*N*N^3=7*N^4 by ring] at mid
    have low : N ≤ N^4 := Nat.le_self_pow (by decide) _
    change α≤N at letters
    have : 1≤N := by unfold N;omega
    omega
  have high : 20*N^4≤n/2-stride p := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<20*K by positivity)
    calc
      _ = 400*K*N^4 := by ring
      _ ≤ N^2*N^4 := Nat.mul_le_mul_right _ (large.trans (Nat.le_self_pow (by decide) _))
      _ = N^6 := by ring
      _ ≤ _ := rates.states
  unfold budget
  unfold N at *
  omega

private theorem restrict {Y : Type} {b d : ℕ} (view : Input n → Y)
    (D : Finset (Input n)) (enough : 2^(b+d)≤D.card) :
    ∃ H ⊆ D, 2^d≤H.card ∧ (2^b<(D.image view).card ∨ ∀ x∈H, ∀ y∈H, view x=view y) := by
  by_cases many : 2^b<(D.image view).card
  · exact ⟨D,Finset.Subset.refl _,(Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_add_left _ _)).trans enough,.inl many⟩
  let J := D.image view
  let F (j) := D.filter (fun x => view x=j)
  have live : D.Nonempty := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le enough)
  obtain ⟨j,_,best⟩ := Finset.exists_max_image J (fun j => (F j).card) (live.image _)
  have sub : D ⊆ J.biUnion F := fun x h => Finset.mem_biUnion.mpr
    ⟨view x,Finset.mem_image_of_mem view h,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
  have lim := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum best))
  rw [Finset.sum_const,smul_eq_mul] at lim
  rw [pow_add] at enough
  refine ⟨F j,Finset.filter_subset ..,?_,.inr (fun _ h _ k =>
    (Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp k).2.symm)⟩
  exact Nat.le_of_mul_le_mul_left (enough.trans (lim.trans
    (Nat.mul_le_mul_right _ (le_of_not_gt many)))) (Nat.two_pow_pos _)

set_option maxHeartbeats 1200000 in
theorem prepare (s : Supply) (m : Cube.Machines) (core : Cube.Core p T)
    (P : Pairs p n) (rates : Rates p K n) (z : Bits) (pos : 0<K)
    (large : 400*K≤p.length) (size : 2^E≤p.length^3)
    {A : List (List ℕ)}
    (legal : ∀ u v, PNP.TriangleSimulation.signature s.reader.level (Complexity.pair u v)∈A)
    (letters : A.toFinset.card≤p.length) {Y : Type} (view : Input n → Y) :
    ∃ a : Panel s m P z E, plentiful s m P z view ∨
      ∀ x y, view (a.code x)=view (a.code y) := by
  obtain ⟨L,c,count,ok,tails⟩ := P.fibre core m.chooses rates.fee.le (Nat.div_le_self ..)
  let d := (6*p.length+1)*2^E+1
  let alphabet := A.toFinset ×ˢ A.toFinset
  let see (x) := (IndexSAT.report s P x [],Refund.view s P z x)
  have lim (x) (_ : x∈L) : see x∈alphabet := Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr (legal _ _),List.mem_toFinset.mpr (legal _ _)⟩
  have enough : alphabet.card*2^(budget p n+d)≤L.card := by
    have a : A.toFinset.card≤2^A.toFinset.card := Nat.lt_two_pow_self.le
    have bound : alphabet.card ≤ 2^(2*A.toFinset.card) := by
      rw [show alphabet=A.toFinset ×ˢ A.toFinset from rfl,Finset.card_product,two_mul,pow_add]
      exact Nat.mul_le_mul a a
    exact (Nat.mul_le_mul_right _ bound).trans
      ((pow_add 2 _ _).symm.trans_le
        ((Nat.pow_le_pow_right (by decide) (reserve rates pos large size letters)).trans count))
  have nonempty : L.Nonempty := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le count)
  obtain ⟨f,inj,mem,same⟩ := IndexSAT.pick_group (E:=budget p n+d) see lim enough nonempty
  let D := Finset.univ.image f
  have card : 2^(budget p n+d)≤D.card := by
    unfold D
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have sub : D ⊆ L := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact mem i
  have now (x) (hx : x∈D) (y) (hy : y∈D) : P.now m.D.fn x=P.now m.D.fn y :=
    (ok.1 _ (sub hx)).1.trans (ok.1 _ (sub hy)).1.symm
  have agree (x) (hx : x∈D) (y) (hy : y∈D) : see x=see y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact same i j
  obtain ⟨H,inc,big,split⟩ := restrict view D card
  obtain ⟨site,pack,inside,read⟩ := WeftShatter.rich H ((WeftFibre.small rates (2^E)).trans_le big)
  let bits (v : Vec E) : Input (2^E) := fun i => decide (v i≠0)
  let code := fun v => pack (bits v)
  have h (v) : code v∈D := inc (inside _)
  have readBack (v : Vec E) (i : Slot E) : Mask.bit (code v (site i))=v i := by
    unfold code
    rw [read]
    exact (by decide : ∀ b : ZMod 2, Mask.bit (decide (b≠0))=b) _
  refine ⟨⟨site,code,readBack,fun v => tails _ (sub (h v)),
    fun x y => now _ (h x) _ (h y),fun x y => congrArg Prod.fst (agree _ (h x) _ (h y)),
    fun x y => congrArg Prod.snd (agree _ (h x) _ (h y))⟩,?_⟩
  rcases split with bigD|fixed
  · exact .inl ⟨D,bigD,fun x hx y hy => ⟨now _ hx _ hy,congrArg Prod.fst (agree _ hx _ hy),
      congrArg Prod.snd (agree _ hx _ hy)⟩,fun _ hm => tails _ (sub hm)⟩
  exact .inr (fun x y => fixed _ (inside (bits x)) _ (inside (bits y)))

end
end FinalWeave.Weft
#print axioms FinalWeave.Weft.prepare
