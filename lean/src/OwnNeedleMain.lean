import OwnNeedleFamily

/-! Horizontal information cost in the original verifier. The
self-page, comparison string, all positions and the target map
can be known in advance. Only the selected code is queried. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Quant Slice
open scoped Classical
noncomputable section

variable {j : ℕ} {A : TM j} {x : Qualified A} {D : Finset ℕ}
  {base : Bits} {site : ℕ → ℕ} {G : ℕ → RawCircuit} {row : ℕ → Bits} {σ : Type}

def wrong (p : Bits) (c : ℕ → RawCircuit) (i : ℕ) (r : Bits) :=
  r.length=Shore.width p ∧ Shore.rawTest p (c i).encode r≠[true]

abbrev encodedFamily (G : ℕ → RawCircuit) := fun i => (G i).encode

namespace Test
variable (h : Test A x D base site G row)
include h

theorem sole {i : ℕ} (hi : i∈D) (r : Bits) :
    wrong ((Own.family A).packet x) G i r ↔ r=row i := by
  have e := (h.one _ hi).2.1
  exact ⟨fun b => (e.2.2 r).mp b.2,fun eq => ⟨eq.symm ▸ e.2.1,(e.2.2 _).mpr eq⟩⟩

theorem separated : Separate D (wrong ((Own.family A).packet x) G) := by
  intro i hi k hk r a b
  exact h.rows hi hk (((h.sole hi r).mp a).symm.trans ((h.sole hk r).mp b))

theorem adaptive (P : Probe σ Bits) (t : ℕ) :
    (wins P D (encodedFamily G) (wrong ((Own.family A).packet x) G) t).card≤t+1 :=
  success h.family h.separated P t

theorem adapt_used (P : Probe σ Bits) (t : ℕ) :
    (wins P D (encodedFamily G) (wrong ((Own.family A).packet x) G) t).card≤
      (P.used base t ∩ D.image site).card+1 :=
  success_used h.family h.separated P t

theorem price {P : Probe σ Bits} (many : 2≤D.card)
    (ok : solves P D (encodedFamily G) (wrong ((Own.family A).packet x) G)) :
    2≤(D.filter (fun i => D.card-1≤P.depth (encodedFamily G i))).card ∧
    (D.card-1)*(D.card+2)≤2*∑ i∈D, P.depth (encodedFamily G i) :=
  ⟨two_long h.family h.separated ok many,average h.family h.separated ok⟩

theorem missed_at {F : Bits → Bits} (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (P : Probe σ Bits) (t : ℕ)
    (compute : ∀ i∈D, P.answer (encodedFamily G i) t=some (F (pair ((Own.family A).packet x) (encodedFamily G i))))
    (few : (P.used base t ∩ D.image site).card+1<D.card) :
    ∃ i∈D, Coast.Eligible Shore.dom Shore.body Shore.width ((Own.family A).packet x) (encodedFamily G i) := by
  have lt := (h.adapt_used P t).trans_lt few
  have missing : ¬D⊆wins P D (encodedFamily G) (wrong ((Own.family A).packet x) G) t :=
    fun all => lt.not_ge (Finset.card_le_card all)
  obtain ⟨i,a,b⟩ := Finset.not_subset.mp missing
  refine ⟨i,a,h.missed audit a (fun eq => b ?_)⟩
  exact Finset.mem_filter.mpr ⟨a,_,compute i a,(h.sole a _).mpr eq⟩

theorem uniform {F : Bits → Bits} (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (P : Probe σ Bits) (t : ℕ)
    (compute : ∀ i∈D, P.answer (encodedFamily G i) t=some (F (pair ((Own.family A).packet x) (encodedFamily G i)))) :
    D.card≤(P.used base t ∩ D.image site).card+1 ∧ D.card≤t+1 := by
  have sub : D⊆wins P D (encodedFamily G) (wrong ((Own.family A).packet x) G) t := by
    intro i a
    have ok := mandatory A x audit
    exact Finset.mem_filter.mpr ⟨a,_,compute i a,ok _ (h.one _ a).2.1.1.2⟩
  exact ⟨(Finset.card_le_card sub).trans (h.adapt_used P t),
    (Finset.card_le_card sub).trans (h.adaptive P t)⟩

end Test

def Wall (A : TM j) (x : Qualified A) (K : ℕ) :=
  ∃ (D : Finset ℕ) (base : Bits) (site : ℕ → ℕ) (G : ℕ → RawCircuit) (r : ℕ → Bits),
    2≤D.card ∧ (length A x)^3≤K*D.card ∧ Test A x D base site G r ∧
    D.card≤base.length ∧ base.length≤(length A x)^3 ∧
    ∀ (σ : Type) (P : Probe σ Bits),
      (∀ t, (wins P D (encodedFamily G) (wrong ((Own.family A).packet x) G) t).card≤t+1) ∧
      (solves P D (encodedFamily G) (wrong ((Own.family A).packet x) G) →
        2≤(D.filter (fun i => D.card-1≤P.depth (encodedFamily G i))).card ∧
        (D.card-1)*(D.card+2)≤2*∑ i∈D, P.depth (encodedFamily G i))

theorem wall {K : ℕ} (b : Block A x K) : Wall A x K := by
  obtain ⟨d,z,s,c,f,n,l,h⟩ := b
  obtain ⟨i,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) n)
  obtain ⟨_,p,q,_⟩ := h.sizes i m
  exact ⟨d,z,s,c,f,n,l,h,q,p,fun _ P => ⟨h.adaptive P,h.price n⟩⟩

theorem main (A : TM j) (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x → Wall A x K := by
  obtain ⟨K,N,g,e⟩ := blocks_at A active
  exact ⟨K,N,g,fun x l => wall (e x l)⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.Test.missed_at
#print axioms CoastlineQ.Own.Needle.Test.uniform
#print axioms CoastlineQ.Own.Needle.main
