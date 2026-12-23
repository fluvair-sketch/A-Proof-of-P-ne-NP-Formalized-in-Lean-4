import Observation

/-! # Using only the serialized public wire

All three components of `base` and its finite shape tag can be recovered
at one fixed original level of the physical wire. No promise about a
uniform evaluator of growing levels is used.
-/
namespace RawWire
open Complexity PNP Observation LivePairs FixedTests Book QuotientWalk
open PNP.PrefixLanguage (Word)
open PNP.TriangleSimulation (signature signature_refines)
open scoped Classical
noncomputable section

def names (k : ℕ) (p : Page) := signature k (wire p)

def Uniform := ∃ L ∈ P, ∀ p a, (wire (Book.next a p) ∈ L ↔ wire p ∉ L)

theorem bits_inj : Function.Injective bits := by
  rintro ⟨⟨a,b,c,d⟩,e,f⟩ ⟨⟨g,h,i,j⟩,k,l⟩ eq
  simp [bits] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

theorem refine_level (k : ℕ) : ∃ m, ∀ x y, names m x = names m y → base k x = base k y := by
  have fst := pairFst_mem_FP
  have snd := pairSnd_mem_FP
  have both := mem_FP_comp snd fst
  obtain ⟨i,ctl⟩ := modulus fst 128
  obtain ⟨j,pay⟩ := modulus snd k
  obtain ⟨l,q⟩ := modulus both k
  let m := max (max k i) (max j l)
  refine ⟨m,?_⟩
  intro x y e
  have down (n) (le : n ≤ m) : signature n (wire x) = signature n (wire y) := by
    obtain ⟨d,h⟩ := signature_refines le
    exact (h _).symm.trans ((congrArg d e).trans (h _))
  have tagEq := ctl _ _ (down i (by unfold m;omega))
  rw [wire,wire,pairFst_pair,pairFst_pair] at tagEq
  have labels := bits_inj (IndexProbe.isolate _ _ 128 (by simp [bits]) tagEq)
  have pq := q _ _ (down l (by unfold m;omega))
  simp only [Function.comp_apply,wire,payload,pairSnd_pair,pairFst_pair] at pq
  have pp := pay _ _ (down j (by unfold m;omega))
  simp only [wire,pairSnd_pair] at pp
  exact Prod.ext labels (Prod.ext pq (Prod.ext pp (down _ (by unfold m;omega))))

theorem base_to_wire {k} (h : Bicolor machine (base k)) : ∃ m, Bicolor machine (names m) := by
  obtain ⟨m,smaller⟩ := refine_level k
  obtain ⟨f,ok⟩ := h
  have desc : DescentLaw.Descends Set.univ (names m) (f ∘ base k) :=
    fun x _ y _ e => congrArg f (smaller _ _ e)
  obtain ⟨d,spec⟩ := (DescentLaw.factor_iff _ _ _).mp desc
  refine ⟨m,d,fun p a => ?_⟩
  rw [← spec _ (Set.mem_univ _),← spec _ (Set.mem_univ _)]
  exact ok p a

theorem uniform_iff : Uniform ↔ ∃ k, Bicolor machine (names k) := by
  constructor
  · rintro ⟨L,hL,r⟩
    obtain ⟨k,f,t⟩ := (test_iff _).mp hL
    refine ⟨k,f,?_⟩
    intro p a e
    change f (signature k (wire (Book.next a p))) = f (signature k (wire p)) at e
    rw [t,t] at e
    have contra : (wire p ∈ L ↔ wire p ∉ L) := (decide_eq_decide.mp e).symm.trans (r p a)
    exact iff_not_self contra
  · rintro ⟨k,d,ok⟩
    let L : Language := {x | d (signature k x) = true}
    refine ⟨L,FPPred.mem_P (FixedTests.read k (fun t => d t = true)),?_⟩
    intro p a
    change d (names k (machine.J a p)) = true ↔ ¬ d (names k p) = true
    exact (by decide : ∀ i j : Bool, i ≠ j → (i = true ↔ ¬ j = true)) _ _ (ok p a)

theorem wire_to_panel {k} (h : Bicolor machine (names k)) : Bicolor machine (panel k) := by
  obtain ⟨c,ok⟩ := h
  exact ⟨fun y => c y.1.2.2.2,ok⟩
end
end RawWire
