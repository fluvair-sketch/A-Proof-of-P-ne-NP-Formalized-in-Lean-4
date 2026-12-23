import NameComplexity

/-! One unlabelled middle table for the two isomorphic expansions.
In the following formulas the solver's input is z, with an address
for a Boolean table lookup. No identifier of a source or a branch. -/
namespace KnotRoundTrip.Next.NameSwap
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Elevator.Middle
open Thread (best Built Public candidate)
open Register (Gate)
open KnotRoundTrip.Next.Center (legal atCenter observed)
open scoped Classical
noncomputable section

def relation : Language := {t | pairSnd t=fromBoard false (pairFst t) ∨
    pairSnd t=fromBoard true (pairFst t)}
def issue := Center.issued relation
def here (x : W) := atCenter issue (panel x)
def point (x : W) := Guard.start (label false x)

theorem options {z v : W} : legal relation z v ↔ v=fromBoard false z ∨ v=fromBoard true z := by
  simp only [legal,relation,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
theorem graph : relation∈P := by
  have a (i) := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (generate i))
  exact FPPred.mem_P ((a false).or (a true))
theorem arm (s : Bool) (x : W) : legal relation (panel x) (label s x) := by
  apply options.mpr;cases s;exact .inl rfl;exact .inr rfl

theorem same (s : Bool) (x : W) : point x=Guard.start (label s x) := by
  cases s;exact rfl;exact (common _).2.1

theorem admitted (s : Bool) (x : W) : candidate (label s x) (point x) := by
  rw [same s];exact Shape.accepted (empty s x)
theorem top (x : W) : best (label false x) (point x) :=
  (highest false x).mpr (fun h => Bool.false_ne_true h.1)

theorem defect (s : Bool) (x : W) :
    ¬best (label s x) (point x) ↔ s=true ∧ x∈SAT.language := by
  rw [same s,highest,not_not]

theorem cover (x a : W) :
    Center.covers relation (panel x) a ↔ a=point x ∨ best (label true x) a := by
  constructor
  · rintro ⟨v,u,h⟩
    rcases options.mp u with q|q
    · subst v;exact .inl ((Thread.max_unique _).unique h (top x))
    subst v;exact .inr h
  rintro (rfl|p)
  · exact ⟨_,arm false x,top x⟩
  exact ⟨_,arm true x,p⟩

theorem returns (s : Bool) (x a : W) :
    Reverse.returned (here x) (label s x) a ↔ s=true ∧ x∈SAT.language ∧ a=point x := by
  rw [here,issue,Center.witnessed,cover]
  constructor
  · rintro ⟨v,t,h|h⟩
    · subst a
      have p := (defect _ _).mp t
      exact ⟨p.1,p.2,rfl⟩
    cases s
    · have e := le_antisymm ((top x).2 a v) (h.2 _ (admitted true x))
      exact (t (e.symm ▸ top x)).elim
    exact (t h).elim
  rintro ⟨rfl,y,rfl⟩
  exact ⟨admitted _ _,(defect _ _).mpr ⟨rfl,y⟩,.inl rfl⟩

theorem support (s : Bool) (x : W) :
    Reverse.lastSet (here x) (label s x) =
    if s=true ∧ x∈SAT.language then {point x} else ∅ := by
  ext a
  rw [Reverse.last_mem,returns]
  split <;> simp_all

variable {g : W → W} {D : Gate}

theorem cost (b : ∀ u, Built u (g u)) (s : Bool) (x : W) :
    observed g issue (panel x) (label s x) =
      if s=true ∧ x∈SAT.language then 3 else 1 := by
  have q : Plain.sound (label s x) (g (label s x)) (here x (label s x)) :=
    Center.honest b relation _ _ (arm s x)
  change Plain.price (label s x) (g (label s x))
    (Reverse.norm (here x) (label s x)) = _
  rw [(Reverse.original (b _) q).2.2.1,support]
  split <;> simp

theorem universal (b : ∀ u, Built u (g u)) (r : Center.safe g relation D)
    {x : W} (t : x∈SAT.language) :
    Reverse.returned (atCenter D (panel x)) (label true x) (point x) ∧
    3≤observed g D (panel x) (label true x) := by
  have k := (Center.minimum b (arm true x)).2.2 D r
  have p := cost b true x
  rw [ite_eq_left ⟨rfl,t⟩] at p
  exact ⟨(Reverse.active _ _ _).mpr ⟨⟨(Center.replies b).mp r _ _
    ⟨_,arm false x,top x⟩,admitted _ _⟩,(defect _ _).mpr ⟨rfl,t⟩⟩,p.symm.le.trans k.2⟩

end
end KnotRoundTrip.Next.NameSwap
