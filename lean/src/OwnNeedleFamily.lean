import OwnNeedleCost
import OwnNeedleProbe

/-! Every legal input differs from one common comparison string
in one bit. A forced row determines its clock, and in this family
even the position of the differing bit is injective. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Quant Slice
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A)

structure Test (A : TM j) (x : Qualified A) (D : Finset ℕ)
    (base : Bits) (site : ℕ → ℕ) (G : ℕ → RawCircuit) (row : ℕ → Bits) : Prop where
  one : ∀ i∈D, Single A x i base (site i) (G i) (row i)

variable {A x} {D : Finset ℕ} {base : Bits} {site : ℕ → ℕ} {G : ℕ → RawCircuit}
    {row : ℕ → Bits} {i k : ℕ}

theorem Flip.eq {a b c : Bits} {p : ℕ} (u : Flip a c p) (v : Flip b c p) : a=b := by
  apply List.ext_getElem?
  intro n
  by_cases h : n=p
  · subst n;exact u.2.1.trans v.2.1.symm
  exact (u.2.2.2 _ h).trans (v.2.2.2 _ h).symm

namespace Test
variable (data : Test A x D base site G row)
include data

theorem rows : Set.InjOn row ↑D := by
  intro a ha b hb e
  have first := Slice.decoded A x (data.one a ha).2.2
  rw [e] at first
  exact Slice.unique first (Slice.decoded A x (data.one b hb).2.2)

theorem codes : Set.InjOn (fun i => (G i).encode) ↑D := by
  intro a ha b hb e
  have h := ((data.one a ha).2.1.2.2 (row a)).mpr rfl
  change (G a).encode=(G b).encode at e
  rw [e] at h
  exact data.rows ha hb (((data.one b hb).2.1.2.2 _).mp h)

theorem family : Family D (fun i => (G i).encode) base site := by
  refine ⟨fun i l => (data.one i l).1.2.2.2,?_⟩
  intro a ha b hb e
  have u := (data.one a ha).1
  rw [e] at u
  exact data.codes ha hb (u.eq (data.one b hb).1)

theorem sizes (i : ℕ) (h : i∈D) :
    (G i).encode.length=base.length ∧ base.length≤(length A x)^3 ∧
      D.card≤base.length ∧ site i<base.length := by
  have fit (k : ℕ) (m : k∈D) : site k<base.length :=
    (List.getElem?_eq_some_iff.mp (data.one k m).1.2.2.1).choose
  have yes := data.one i h
  have sub : D.image site⊆Finset.range base.length := by
    intro k a
    obtain ⟨u,l,rfl⟩ := Finset.mem_image.mp a
    exact Finset.mem_range.mpr (fit u l)
  have many := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn data.family.inj,Finset.card_range] at many
  exact ⟨yes.1.1,yes.1.1.symm.trans_le yes.2.1.1.2,many,fit i h⟩

theorem locate {F : Bits → Bits} (h : reply ((Own.family A).packet x) F) :
    ∀ i∈D, F (G i).encode=row i :=
  fun i mem => Slice.forced A x h (data.one i mem).2.1

theorem missed {F : Bits → Bits} (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (hit : i∈D) (other : F (pair ((Own.family A).packet x) (G i).encode)≠row i) :
    Coast.Eligible Shore.dom Shore.body Shore.width ((Own.family A).packet x) (G i).encode :=
  Slice.original_witness A x (data.one i hit).2.1 audit other

end Test

def Block (A : TM j) (x : Qualified A) (K : ℕ) :=
  ∃ (D : Finset ℕ) (base : Bits) (site : ℕ → ℕ) (G : ℕ → RawCircuit) (r : ℕ → Bits),
    2≤D.card ∧ (length A x)^3≤K*D.card ∧ Test A x D base site G r

theorem blocks_at (A : TM j) (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x → Block A x K := by
  obtain ⟨K,N,p,get⟩ := many_codes A active
  refine ⟨K,N,p,fun x l => ?_⟩
  obtain ⟨t,z,lo,scale,e⟩ := get x l
  let S := returnTimes A x t
  have pick (i : ℕ) : ∃ a C r, i∈S → Single A x i z a C r := by
    by_cases h : i∈S
    · obtain ⟨a,C,r,ok⟩ := e i h
      exact ⟨a,C,r,fun _ => ok⟩
    exact ⟨0,[],[],fun m => (h m).elim⟩
  choose a C r ok using pick
  have count : 2≤S.card := by
    have lower := Slice.many A x lo
    have n := Nat.pow_le_pow_left lo 2
    unfold S;omega
  exact ⟨S,z,a,C,r,count,scale,⟨ok⟩⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.Test.family
#print axioms CoastlineQ.Own.Needle.Test.sizes
#print axioms CoastlineQ.Own.Needle.blocks_at
