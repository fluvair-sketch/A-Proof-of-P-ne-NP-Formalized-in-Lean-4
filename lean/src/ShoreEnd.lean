import ShoreCycle

/-! The actual negative self packet has both complete local tests
and a global obstruction. Under collapse one fixed algorithm finds
an original failure row for every proposed short word. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}
open PNPBlueprint.FixedAlternation
open Coast (Contract Request Linked)
open CoastlineQ (Original)
variable {A : TM j} {pad : ℕ} {p : Bits} {R : Bits → Bits}

open Finset
def escaped (R : Bits → Bits) (p : Bits) :=
  ∀ S : Finset Bits, S.card≤Coast.Native.limit p.length →
  ∃ c : Bits, c.length≤p.length^3 ∧ holds p c S ∧
    (R (pair p c)).length=width p ∧ rawTest p c (R (pair p c))≠[true] ∧ R (pair p c)∉S

theorem challenge (r : real A pad) (n : 1024≤(page A pad).length)
    (u : Coast.uniformRow dom body width R) : escaped R (page A pad) := by
  let p := page A pad
  have v : p∈dom := uniformCompactDomain_own A pad
  have e : ¬Original dom width body p := mt (original _).mpr (no r)
  intro S t
  obtain ⟨c,l,h⟩ := arbitrary r n S t
  have f := (u p v c).mp (fun k => e ⟨v,c,l,k⟩)
  have d : rawTest p c (R (pair p c))≠[true] :=
    fun g => f.2 ((applies _ _ _).mpr ⟨v,g⟩)
  exact ⟨c,l,h,f.1,d,fun k => d (h _ k)⟩

def unpaid (p : Bits) :=
  ∃ S, Obstruction p S ∧
  ∃ F : ↥S → Bits, Function.Injective F ∧
     ∀ j, (F j).length≤p.length^3 ∧ ∀ r∈S, rawTest p (F j) r=[true] ↔ r≠j.val

theorem barrier (r : real A pad) (n : 1024≤(page A pad).length) :
    let p := page A pad
    p∉Q ∧ all_fit p ∧ unpaid p ∧
    ∀ {G : Type} [Group G] {E : Bits → Bits → Bits → G}, Rule p E →
      ∀ a g, Walk p E a a g → g=1 := by
  obtain ⟨S,v⟩ := obstructed r n
  exact ⟨no r,arbitrary r n,⟨S,v,facets v⟩,by intro G inst E h;exact closed (arbitrary r n) n h⟩

theorem reinforced (eq : P=NP) :
    Q∈P ∧ (∃ F∈FP, ∀ p, p∈Q ↔ Coast.Eligible dom body width p (F p)) ∧
    ∃ R∈FP, Coast.uniformRow dom body width R ∧
      ∀ j a (A : TM j) U, A.DecidesInTime Q U → BigO U (·^a) →
        ∃ cut, ∀ pad≥cut, let p := page A pad
          real A pad ∧ 1024≤p.length ∧ p∉Q ∧ all_fit p ∧ unpaid p ∧ escaped R p := by
  obtain ⟨f,R,t,u⟩ := solutions eq
  refine ⟨compact_SigmaP_two_in_P_under_collapse eq in_level,f,R,t,u,fun _ _ A _ q p => ?_⟩
  obtain ⟨k,v⟩ := cofinal q p
  refine ⟨k,fun pad l => ?_⟩
  obtain ⟨r,n⟩ := v pad l
  obtain ⟨o,s,y,_⟩ := barrier r n
  exact ⟨r,n,o,s,y,challenge r n u⟩
end
end KnotRoundTrip.Next.Shore
