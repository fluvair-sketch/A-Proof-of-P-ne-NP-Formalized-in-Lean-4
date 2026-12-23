import PrefixBoard
import PrefixPiece

/-! A bound on all left derivatives of the length-truncated public
language. The delimiter or a binary symbol may be cut midway. Ill-formed
strings are included. This counts residuals, with no time bound on
distinguishing two residuals or evaluating one of them. -/
namespace Elevator.Residual
open Complexity Complexity.SAT BarrierRoundTrip VerifierLift.Count
open PrefixParse
open scoped Classical
noncomputable section

variable {L : ℕ} {x y z : Bits}
def row (L : ℕ) (x : Bits) : Set Bits :=
  {z | (x++z).length≤L ∧ x++z ∈ Circuit.closed}

theorem well_formed {u : Bits} (ok : u∈Circuit.closed) :
    ∃ (φ : CNF) (n : ℕ), φ.Is3CNF ∧ u=pair φ.encode (List.replicate n true) := by
  obtain ⟨a,s,_⟩ := ok
  have wit : ThreeSAT.Witness (pairFst u) (Pinned.easy++a) := (s.2.2 none).1
  obtain ⟨⟨φ,eq,_,_⟩,syn⟩ := wit
  refine ⟨φ,a.length,(ThreeSAT.Syntax.encode_mem_language_iff _).mp ?_,?_⟩
  · rwa [← eq]
  · rw [← eq];exact s.1.symm

theorem replace {φ ψ : CNF} (a : φ.Is3CNF)
    (len : φ.encode.length=ψ.encode.length) (set : φ.toFinset=ψ.toFinset)
    (z : Bits) (ok : block φ++z∈Circuit.closed) : block ψ++z∈Circuit.closed := by
  obtain ⟨f,n,syn,eq⟩ := well_formed ok
  obtain ⟨τ,_,rfl⟩ := cut a syn eq
  rw [PrefixParse.join] at ok ⊢
  exact (PrefixView.answer _ (PrefixView.suffix len set _)).mp ok

theorem preserved {φ ψ : CNF} (a : φ.Is3CNF) (b : ψ.Is3CNF)
    (len : φ.encode.length=ψ.encode.length) (set : φ.toFinset=ψ.toFinset)
    (s : Bits) : row L (block φ++s)=row L (block ψ++s) := by
  have sz : (block φ).length=(block ψ).length := by
    rw [block,block,doubleBits_length,doubleBits_length,len]
  ext z
  simp only [row,Set.mem_ofPred_eq,List.append_assoc,List.length_append,sz]
  exact and_congr Iff.rfl ⟨replace a len set _,replace b len.symm set.symm _⟩

abbrev Tags (L : ℕ) := Option (↥(allowed L) × Fin (L+1) × Tip L × Fin (L+1))

def tagged (L : ℕ) (x : Bits) : Tags L → Prop
  | none => row L x=∅
  | some (s,n,t,r) => ∃ φ : CNF, φ.Is3CNF ∧ φ.toFinset=s.val ∧
      φ.encode.length=n.val ∧ x=block φ++(fringe t).take r.val

theorem covers (L : ℕ) (x : Bits) : ∃ t, tagged L x t := by
  by_cases dead : row L x = ∅
  · exact ⟨none,dead⟩
  obtain ⟨z,sz,yes⟩ := Set.nonempty_iff_ne_empty.mpr dead
  obtain ⟨φ,n,good,e⟩ := well_formed yes
  have left : x.length≤L := by rw [List.length_append] at sz;omega
  rw [e,pair_length,List.length_replicate] at sz
  have bound : φ.encode.length≤L := by omega
  obtain ⟨ψ,t,j,syn,cap,q,h⟩ := piece good bound (show n≤L by omega) x.length
  have fit := cap.trans bound
  refine ⟨some (⟨ψ.toFinset,eligible syn fit⟩,⟨ψ.encode.length,Nat.lt_succ_of_le fit⟩,
    t,⟨j,Nat.lt_succ_of_le (q.trans left)⟩),ψ,syn,rfl,rfl,?_⟩
  rwa [← e,List.take_left] at h

theorem coherent {t : Tags L} (u : tagged L x t) (v : tagged L y t) :
    row L x=row L y := by
  rcases t with _|⟨s,n,a,j⟩
  · exact Eq.trans (show row L x=∅ from u) (show row L y=∅ from v).symm
  · obtain ⟨φ,p,g,d,rfl⟩ := u
    obtain ⟨ψ,q,h,f,rfl⟩ := v
    exact preserved p q (d.trans f.symm) (g.trans h.symm) _

/-- An equivalence relation on prefixes coming from all possible
continuations. A message is only a mathematical colour of a class. -/
def Capacity (L b : ℕ) := ∃ color : Bits → (Fin b → Bool),
  ∀ x y, color x=color y → row L x=row L y

theorem enough {b : ℕ} (lim : Fintype.card (Tags L)≤2^b) : Capacity L b := by
  choose label spec using covers L
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le (α:=Tags L) (β:=Fin b → Bool)
    (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool];exact lim)
  refine ⟨fun x => h (label x),fun x y e => coherent (spec x) ?_⟩
  rw [h.injective e]
  exact spec y

end
end Elevator.Residual
#print axioms Elevator.Residual.preserved
#print axioms Elevator.Residual.coherent
#print axioms Elevator.Residual.enough
