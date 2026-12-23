import OwnCubePressCubicSize

/-! All positive integer degrees, all seeds and every table of
one or two states, on the original paired input. For every E at
least 22 the same two-state records conceal a diagonal entry
for at least half of the rows. The larger fixed scan still works. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared.Binary
open PNP.TriangleSimulation (signature inventory mem_inventory Probe)
open VerifierLift.Binary (signal raw)
variable {E : ℕ} {x y : Input E}

def codeword (x : Input E) : Fin (totalSize E).log2 → Fin 2 :=
  fun i => signal (question x (fun _ => false)) (i.val+1)

def matching (v w : Bits) :=
  ∀ c : Probe, 0<c.size → c.size≤2 → 0<c.degree →
    c.answer (request v)=c.answer (request w)

theorem stable (same : codeword x=codeword y) (d : ℕ) (pos : 0<d) :
    signal (question x (fun _ => false)) d=signal (question y (fun _ => false)) d := by
  by_cases h : d≤(totalSize E).log2
  · have eq := congrFun same ⟨d-1,by omega⟩
    simp only [codeword,Nat.sub_add_cancel pos] at eq
    exact eq
  exact (quiet x _ (lt_of_not_ge h)).trans (quiet y _ (lt_of_not_ge h)).symm

theorem preserves (same : codeword x=codeword y) (j : Input E) :
    matching (code x j) (code y j) := by
  rintro ⟨d,m,t⟩ lo hi pos
  change 0<m at lo
  change m≤2 at hi
  change 0<d at pos
  rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
  · exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))
  exact VerifierLift.Binary.one_table pos (head x y j)
    (shift question frontWord backWord pair_shape row_size col_size d (stable same d pos) j) t

def hidden (n : ℕ) : Finset (Input n) :=
  Finset.univ.filter fun x => ∃ y, y≠x ∧ codeword x=codeword y

theorem sparse (E : ℕ) : ((hidden E)ᶜ).card≤totalSize E := by
  have inj : Set.InjOn codeword (↑((hidden E)ᶜ) : Set (Input E)) := by
    intro i clean j _ same
    by_contra ne
    exact (Finset.mem_compl.mp clean)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,Ne.symm ne,same⟩)
  have high := Finset.card_le_univ (((hidden E)ᶜ).image codeword)
  rw [Finset.card_image_iff.mpr inj,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at high
  exact high.trans (cap E)

theorem density (big : 22≤E) : 2^E≤2*(hidden E).card := by
  have full := Finset.card_add_card_compl (hidden E)
  simp only [Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at full
  have many := sparse E
  have size := enough E big
  omega

theorem larger {k : ℕ} {v w : Bits} (small : matching v w)
    (ne : view k v≠view k w) :
    ∃ c : Probe, c∈inventory k ∧ 3≤c.size ∧ c.answer (request v)≠c.answer (request w) := by
  by_contra! all
  apply ne
  change (inventory k).map (fun c => c.answer (request v))=
    (inventory k).map (fun c => c.answer (request w))
  refine List.map_congr_left fun c h => ?_
  by_cases many : 3≤c.size
  · exact all c h many
  have data := mem_inventory.mp h
  exact small c data.2.1 (by omega) data.1.1

theorem unlimited :
    ∃ K, 2<K ∧ ∀ E≥22, ∃ S : Finset (Input E), 2^E≤2*S.card ∧
      ∀ x∈S, ∃ y, y≠x ∧ code x x∈SAT.language ∧ code y x∉SAT.language ∧
        (code x x).length=(code y x).length ∧
        (∀ t, matching (code x t) (code y t)) ∧
        (∀ k≥K, view k (code x x)≠view k (code y x)) ∧
        ∃ c : Probe, c∈inventory K ∧ 3≤c.size ∧
          c.answer (request (code x x))≠c.answer (request (code y x)) := by
  obtain ⟨K,high,sees⟩ := Scan.upper
  refine ⟨K,high,fun E big => ⟨hidden E,density big,fun x hx => ?_⟩⟩
  obtain ⟨y,ne,same⟩ := (Finset.mem_filter.mp hx).2
  have mark := fun k h => sees k h E x y (Ne.symm ne)
  refine ⟨y,ne,(truth ..).mpr rfl,mt (truth ..).mp ne,?_,preserves same,mark,
    larger (preserves same x) (mark K le_rfl)⟩
  rw [code,code,puzzle,puzzle,CNF.encode_append,CNF.encode_append,
    List.length_append,List.length_append,len x y]
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.preserves
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.sparse
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.density
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.unlimited
