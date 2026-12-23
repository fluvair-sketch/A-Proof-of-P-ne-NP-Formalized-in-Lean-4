import OwnBareStar
import OwnNeedleMain
import OwnPortReadout

/-! A legal central certificate and legal one-bit neighbors can
coexist on a positive page of the original language. Acceptance
of the page and sensitivity of the certificate test are distinct. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits width)
open Quant
open scoped Classical
noncomputable section

variable {j t K : ℕ} {A : TM j} {pad : ℕ} {D : Finset ℕ} {B : RawCircuit}
  {site : ℕ → ℕ} {G : ℕ → RawCircuit} {row : ℕ → Bits} {p : Bits}

def Valid (p c : Bits) := Coast.Eligible Shore.dom Shore.body Shore.width p c

structure Data (A : TM j) (pad : ℕ) (D : Finset ℕ)
    (B : RawCircuit) (site : ℕ → ℕ) (G : ℕ → RawCircuit) (row : ℕ → Bits) : Prop where
  formed : original A pad B
  one : ∀ i∈D, Single A pad B i (site i) (G i) (row i)

namespace Data
variable (u : Data A pad D B site G row)
include u

theorem rows : Set.InjOn row ↑D := by
  intro i hi k hk e
  have hit := (u.one i hi).2.2.2.2
  rw [e] at hit
  exact Slice.unique hit (u.one k hk).2.2.2.2

theorem family : Needle.Family D (fun i => (G i).encode) B.encode site := by
  refine ⟨fun i m => (u.one i m).2.1.2.2.2,?_⟩
  intro i hi k hk eq
  have first := u.one i hi
  have last := u.one k hk
  have diff := first.2.1
  rw [eq] at diff
  have same := diff.eq last.2.1
  have bad := (first.2.2.2.1 (row i)).mpr rfl
  rw [same] at bad
  exact u.rows hi hk ((last.2.2.2.1 _).mp bad)

theorem no {i : ℕ} (hit : i∈D) : ¬Valid (Shore.page A pad) (G i).encode := by
  rintro ⟨_,_,check⟩
  have test := u.one i hit
  exact (test.2.2.2.1 (row i)).mpr rfl ((Shore.applies _ _ _).mp (check _ test.2.2.1)).2

theorem density : D.card≤B.encode.length := by
  have sub : D.image site⊆Finset.range B.encode.length := by
    intro k a
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp a
    exact Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp (u.one i m).2.1.2.2.1).choose
  have l := Finset.card_le_card sub
  rwa [Finset.card_image_of_injOn u.family.inj,Finset.card_range] at l

theorem necessary {σ : Type} (P : Needle.Probe σ Bool)
    (center : P.answer B.encode t=some true)
    (reject : ∀ i∈D, ∃ k, P.answer (G i).encode k=some false) :
    D.image site⊆P.used B.encode t ∧ D.card≤t := by
  have sub : D.image site⊆P.used B.encode t := by
    intro a hit
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hit
    by_contra no
    have yes := (u.family.equal (P:=P) m no).trans center
    obtain ⟨k,neg⟩ := reject i m
    exact Bool.false_ne_true (Option.some.inj
      ((P.frozen neg (le_max_right t k)).symm.trans (P.frozen yes (le_max_left t k))))
  have h := (Finset.card_le_card sub).trans (P.size _ _)
  rw [Finset.card_image_of_injOn u.family.inj] at h
  exact ⟨sub,h⟩

theorem check {σ : Type} (P : Needle.Probe σ Bool) (valid : Valid (Shore.page A pad) B.encode)
    (decides : ∀ c, original A pad c → ∃ t, P.answer c.encode t =
      some (decide (Valid (Shore.page A pad) c.encode))) :
    D.image site⊆P.used B.encode (P.depth B.encode) ∧ D.card≤P.depth B.encode := by
  obtain ⟨t,done⟩ := decides _ u.formed
  rw [decide_eq_true valid] at done
  apply u.necessary P (P.exact done).2.1
  intro i m
  obtain ⟨k,v⟩ := decides _ (u.one i m).1
  rw [decide_eq_false (u.no m)] at v
  exact ⟨k,v⟩

end Data

def Positive (A : TM j) (pad K : ℕ) :=
  let p := Shore.page A pad
  p∈Shore.Q ∧
    ∃ (D : Finset ℕ) (B : RawCircuit) (site : ℕ → ℕ) (G : ℕ → RawCircuit) (row : ℕ → Bits),
      p.length^3≤K*D.card ∧ D.card≤B.encode.length ∧
      Data A pad D B site G row ∧ Valid p B.encode ∧
      ∀ (σ : Type) (P : Needle.Probe σ Bool),
        (∀ c, original A pad c → ∃ t, P.answer c.encode t=some (decide (Valid p c.encode))) →
        D.image site⊆P.used B.encode (P.depth B.encode) ∧ D.card≤P.depth B.encode

theorem positive {Q : (machine A).toTM.Q → Prop} (protect : Protection (Select.packet A pad) Q)
    (radius : Radius A pad K Q) : Positive A pad K := by
  obtain ⟨t,_,size,B,ok,read,single⟩ := radius
  obtain ⟨yes,pos⟩ := accepted A pad protect read ok.2
  let D := returnTimes A pad t
  have pick (i : ℕ) : ∃ k C r, i∈D → Single A pad B i k C r := by
    by_cases h : i∈D
    · obtain ⟨k,C,r,v⟩ := single _ h
      exact ⟨k,C,r,fun _ => v⟩
    exact ⟨0,[],[],fun e => (h e).elim⟩
  choose k C r g using pick
  have data : Data A pad D B k C r := ⟨ok,g⟩
  exact ⟨pos,D,B,k,C,r,size,data.density,data,yes,fun _ P => data.check P yes⟩

theorem example_loop : ∃ K N, 0<K ∧ ∀ pad, N≤(Shore.page loop pad).length →
    Positive loop pad K := by
  obtain ⟨Q,protect⟩ := protected_loop
  obtain ⟨K,N,p,make⟩ := always loop forever
  exact ⟨K,N,p,fun pad l => positive (protect pad) (make pad l Q)⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.Data.necessary
#print axioms CoastlineQ.Own.Bare.Data.check
#print axioms CoastlineQ.Own.Bare.example_loop
