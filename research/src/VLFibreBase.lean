import VLLayouts
import VLRange

/-!
Multiplicity of the equal-length fibre. The target fixes the first
m+1 bits to the alternating pattern starting in false. Every flipped
bit forces a different critical clause in any 3-CNF realizing this row.
-/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Count (cost cost_eq)

def alt (i : ℕ) : Bool := decide (i%2=1)
def len (m : ℕ) := (m+1)*(m+1)+13*(m+1)
def fixed (m : ℕ) (w : Word) := ∀ i : Fin (m+1), Assignment.get w i.val = alt i.val
def seed (m : ℕ) := List.ofFn fun i : Fin (m+1) => alt i.val
def flip {m : ℕ} (i : Fin (m+1)) :=
  List.ofFn fun j : Fin (m+1) => if j=i then !(alt i.val) else alt j.val

def Shape (m : ℕ) (φ : CNF) := φ.Is3CNF ∧ φ.encode.length = len m ∧
  ∀ w : Word, w.length ≤ len m + 1 → (CNF.eval w φ = true ↔ fixed m w)

def sourceSet (m : ℕ) : Set Word :=
  {x | x.length = len m ∧ ∀ w : Word,
        ThreeSAT.Witness x w ↔ w.length ≤ len m + 1 ∧ fixed m w}

def targetSet (m : ℕ) : Set Word :=
  {x | x.length = len m ∧ ∀ w : Word,
        Range.R x w ↔ w.length ≤ len m + 1 ∧ fixed m w}

variable {m : ℕ} {φ : CNF}

theorem seed_bit (i : Fin (m+1)) : Assignment.get (seed m) i.val = alt i.val :=
  Area.wordGet _ _

theorem seed_short (m : ℕ) : (seed m).length ≤ len m + 1 := by
  rw [seed,List.length_ofFn,len]
  omega

theorem flip_bit (i : Fin (m+1)) : Assignment.get (flip i) i.val = !(alt i.val) := by
  rw [flip,Area.wordGet,ite_eq_left rfl]

theorem unchanged (i : Fin (m+1)) (j : ℕ) (ne : j ≠ i.val) :
    Assignment.get (flip i) j = Assignment.get (seed m) j := by
  by_cases h : j < m+1
  · let a : Fin (m+1) := ⟨j,h⟩
    have diff : a ≠ i := fun e => ne (congrArg Fin.val e)
    change Assignment.get (flip i) a.val = Assignment.get (seed m) a.val
    rw [flip,Area.wordGet,ite_eq_right diff,seed_bit]
  · have a : (flip i).length ≤ j := by rw [flip,List.length_ofFn];omega
    have b : (seed m).length ≤ j := by rw [seed,List.length_ofFn];omega
    rw [Assignment.get, Assignment.get,List.getElem?_eq_none a,List.getElem?_eq_none b]

theorem meaning (x : Word) :
    x ∈ sourceSet m ↔ ∃ φ : CNF, x = φ.encode ∧ Shape m φ := by
  constructor
  · rintro ⟨size,ok⟩
    have good := (ok _).mpr ⟨seed_short m,seed_bit⟩
    obtain ⟨⟨ψ,rfl,_,_⟩,syntaxOK⟩ := good
    have legal := (ThreeSAT.Syntax.encode_mem_language_iff _).mp syntaxOK
    refine ⟨ψ,rfl,legal,size,fun w short => ?_⟩
    constructor
    · intro hit
      exact ((ok w).mp ⟨⟨ψ,rfl,by rwa [size],hit⟩,syntaxOK⟩).2
    · intro fix
      obtain ⟨⟨u,e,_,h⟩,_⟩ := (ok w).mpr ⟨short,fix⟩
      exact CNF.encode_injective e ▸ h
  · rintro ⟨ψ,rfl,legal,size,ok⟩
    refine ⟨size,fun w => ?_⟩
    constructor
    · rintro ⟨⟨f,e,bound,h⟩,_⟩
      have same := CNF.encode_injective e
      subst f
      rw [size] at bound
      exact ⟨bound,(ok w bound).mp h⟩
    · rintro ⟨bound,h⟩
      exact ⟨⟨ψ,rfl,by rwa [size],(ok w bound).mpr h⟩,
        (ThreeSAT.Syntax.encode_mem_language_iff _).mpr legal⟩

theorem targets (x : Word) : x ∈ targetSet m ↔ x ∈ sourceSet m ∧ x ∈ Range.D := by
  constructor
  · rintro ⟨size,ok⟩
    have good := (ok _).mpr ⟨seed_short m,seed_bit⟩
    exact ⟨⟨size,fun w => (and_iff_right good.1).symm.trans (ok w)⟩,good.1⟩
  · rintro ⟨⟨size,ok⟩,pass⟩
    exact ⟨size,fun w => (and_iff_right pass).trans (ok w)⟩

def Critical (i : Fin (m+1)) (c : Clause) :=
  c.length = 3 ∧ Clause.eval (seed m) c = true ∧ Clause.eval (flip i) c ≠ true

theorem critical (h : Shape m φ) (i : Fin (m+1)) :
    ∃ c ∈ φ, Critical i c := by
  have n : ¬fixed m (flip i) := by
    intro fix
    have e := (flip_bit i).symm.trans (fix i)
    cases alt i.val <;> simp_all
  have short : (flip i).length ≤ len m+1 := by rw [flip,List.length_ofFn,len];omega
  have bad := mt (h.2.2 _ short).mp n
  have good := (h.2.2 _ (seed_short m)).mpr seed_bit
  rw [CNF.eval,List.all_eq_true] at bad good
  push Not at bad
  obtain ⟨c,mem,fail⟩ := bad
  exact ⟨c,mem,h.1 c mem,good c mem,fail⟩

theorem forced {i : Fin (m+1)} {c : Clause} (crit : Critical i c)
    {l : Lit} (mem : l ∈ c) (yes : Lit.eval (seed m) l = true) : l.var = i.val := by
  by_contra ne
  apply crit.2.2
  apply List.any_eq_true.mpr
  exact ⟨l,mem,(Lit.eval_eq_of_agree _ _ _ (unchanged i _ ne)).trans yes⟩

theorem distinguished {i : Fin (m+1)} {c : Clause} (crit : Critical i c) :
    ∃ l ∈ c, l.var = i.val := by
  obtain ⟨l,mem,h⟩ := List.any_eq_true.mp crit.2.1
  exact ⟨l,mem,forced crit mem h⟩

theorem uniqueness {i j : Fin (m+1)} {c : Clause} (a : Critical i c) (b : Critical j c) :
    i = j := by
  obtain ⟨l,mem,h⟩ := List.any_eq_true.mp a.2.1
  exact Fin.ext ((forced a mem h).symm.trans (forced b mem h))

theorem floor {i : Fin (m+1)} {c : Clause} (h : Critical i c) : 14+2*i.val ≤ cost c := by
  have len := h.1
  obtain ⟨l,mem,e⟩ := distinguished h
  rcases c with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp at len
  rw [cost_eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> omega

end
end VerifierLift.Fibre
