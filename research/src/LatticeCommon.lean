import LatticeSeal
import CrossingJump

/-! One matrix of native checks inside a common owner subcube. At column i the selector is run only on the representative. Its row then works across the remaining subcube for EVERY future and previous circuit. The chosen selector itself need not be constant on this subcube. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

variable {X Y : Face m} {R : Word → Word} {C : ℕ → RawCircuit} {r' : ℕ → Word}
def cheap (M : TM j) (m : ℕ) (A : RawCircuit) := A.encode.length≤(length M m)^3
def stage (M : TM j) (X : Face m) (R : Word → Word) (k : ℕ) (C : ℕ → RawCircuit)
    (r : ℕ → Word) :=
  ∀ i<k, cheap M m (C i) ∧ (r i).length=14*length M m+33 ∧
    (∃ v : Digits m, r i=R (pair (packet M v) (C i).encode)) ∧
    stable M X (r i) ∧ (∀ v, live X v → answer M v (r i) (C i)≠[true]) ∧
    ∀ l < i, enforce M X (r l) (C i)

theorem extend (g : strong M m) (s : Crossing.contest R)
    (v : Midpoint X u) (b : stage M X R k C r')
    {A : RawCircuit} (l : cheap M m A) (q : ∀ i<k, answer M u (r' i) A=[true]) :
    ∃ Y, within Y X ∧ Y.pins.card≤X.pins.card+2 ∧
      ∃ r, stage M Y R (k+1) (Function.update C k A) r := by
  let r := R (pair (packet M u) A.encode)
  have no : ¬Coast.Good Shore.body Shore.width (packet M u) A.encode := by
    intro f
    have bound : A.encode.length≤(packet M u).length^3 := by rw [len];exact l
    exact forbidden g u ((Shore.original _).mpr ⟨domain g u,_,bound,f⟩)
  obtain ⟨p,h⟩ := (s _ (domain g u) _).mp no
  have bad : answer M u r A≠[true] := fun e => h ((Shore.applies ..).mpr ⟨domain g u,e⟩)
  obtain ⟨Y,a,t,e,w⟩ := frozen g.1 v r
  refine ⟨Y,a,t,Function.update r' k r,fun i q' => ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ q') with d|rfl
  · obtain ⟨c,i',y,j,n,h⟩ := b _ d
    rw [Function.update_of_ne d.ne,Function.update_of_ne d.ne]
    refine ⟨c,i',y,shrink a j,fun _ u => n _ (a _ u),fun z r => ?_⟩
    rw [Function.update_of_ne (r.trans d).ne]
    exact fun _ u => h _ r _ (a _ u)
  rw [Function.update_self,Function.update_self]
  refine ⟨l,p.trans (row_width g u),⟨u,rfl⟩,e,fun m s h => bad ((w m s A).symm.trans h),?_⟩
  intro z hz
  rw [Function.update_of_ne hz.ne]
  have h := transmit (b z hz).2.2.2.1 v.1 (q z hz)
  exact fun _ k => h _ (a _ k)

theorem find (g : strong M m) (_b : stage M X R k C r')
    (l : k≤Coast.Native.limit (length M m)) (u : Digits m) :
    ∃ A, cheap M m A ∧ ∀ i<k, answer M u (r' i) A=[true] := by
  have t : ((Finset.range k).image r').card≤k :=
    Finset.card_image_le.trans_eq (Finset.card_range k)
  obtain ⟨A,a,d⟩ := fit g u _ (t.trans l)
  exact ⟨A,a,fun _ p => d _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr p))⟩

theorem triangle (g : strong M m) (s : Crossing.contest R) (A : RawCircuit)
    (a : cheap M m A) (l : k≤Coast.Native.limit (length M m)+1) :
    ∃ (X : Face m) (C : ℕ → RawCircuit) (r : ℕ → Word), X.pins.card≤2*k ∧ C 0=A ∧
      stage M X R k C r := by
  induction k with
  | zero =>
    exact ⟨⟨∅,fun _ => false⟩,fun _ => A,fun _ => [],by simp,rfl,fun _ t => by omega⟩
  | succ k ih =>
    obtain ⟨X,C,r,t,u,b⟩ := ih (by omega)
    obtain ⟨v,y⟩ := middle X
    rcases Nat.eq_zero_or_pos k with rfl|z
    · obtain ⟨Y,_,q,w,e⟩ := extend g s y b a (fun i l => by omega)
      exact ⟨Y,_,w,by omega,Function.update_self ..,e⟩
    obtain ⟨A',c,f⟩ := find g b (by omega) v
    obtain ⟨Y,_,p,d,h⟩ := extend g s y b c f
    exact ⟨Y,_,d,by omega,by rw [Function.update_of_ne z.ne,u],h⟩

end Cube

end
end KnotRoundTrip.Next.OwnerRows
