import VLOracleFamily

/-!
A terminating deterministic query procedure is used only through a
necessary property: on each run, any oracle agreeing on the finitely
many words read gives the same answer. Thus lower bounds include
adaptive procedures; the explicit upper bound has no adaptive steps.
-/
namespace VerifierLift.Query
noncomputable section
open scoped Classical
open Complexity
open Source (Word)
open Known (ID cellAt earlier)
variable {x : Word} {m t : ℕ}

abbrev Answer := Word → Word

structure Probe where
  asks : Answer → Finset Word
  votes : Answer → Prop
  stable : ∀ f g, (∀ z ∈ asks f, f z=g z) → (votes f ↔ votes g)

def exactOn (p : Probe) (x : Word) (m t : ℕ) :=
  ∀ D : Finset (ID m), p.votes (oracle x D) ↔ Fault.High t (oracle x D) (input x m)

def inspect (x : Word) (i : ID m) := pair (input x m) (cellAt (input x m) i)
def base (x : Word) (m : ℕ) := oracle x (∅ : Finset (ID m))

theorem inspect_inj (x : Word) : Function.Injective (inspect (m:=m) x) := by
  intro i j eq
  have e := congrArg pairSnd eq
  rw [inspect,inspect,pairSnd_pair,pairSnd_pair] at e
  exact different _ e

def touched (x : Word) (m : ℕ) (p : Probe) : Finset (ID m) :=
  Finset.univ.filter fun i => cellAt (input x m) i ∈ (p.asks (base x m)).image pairSnd

theorem fewer (x : Word) (m : ℕ) (p : Probe) :
    (touched x m p).card ≤ (p.asks (base x m)).card := by
  have sub : (touched x m p).image (cellAt (input x m)) ⊆
      (p.asks (base x m)).image pairSnd := by
    intro y h
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp mem).2
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_image_of_injective _ (different _)] at h

theorem required (p : Probe) (x : Word) (i : ID m)
    (zero : ¬p.votes (base x m)) (yes : p.votes (oracle x {i})) : i∈touched x m p := by
  by_contra off
  have diff (z) (h : z∈p.asks (base x m)) : pairSnd z≠cellAt (input x m) i := by
    intro eq
    exact off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨z,h,eq⟩⟩)
  exact zero ((p.stable _ _ (fun z h => same x i z (diff _ h))).mpr yes)

theorem floor (ht : 2≤t) (p : Probe) (ok : exactOn p x m t) :
    2^m ≤ (p.asks (base x m)).card := by
  have no : ¬p.votes (base x m) := fun h =>
    Finset.not_nonempty_empty ((amplified ht x (∅ : Finset (ID m))).mp ((ok _).mp h))
  have all : touched x m p=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact required _ _ _ no ((ok {i}).mpr ((amplified ht _ _).mpr (Finset.singleton_nonempty i)))
  have le := fewer x m p
  rwa [all,Finset.card_univ,Fintype.card_fin] at le

def readSet (x : Word) (S : Finset (ID m)) : Probe where
  asks _ := S.image (inspect x)
  votes f := ∃ i∈S, f (inspect x i)=earlier (cellAt (input x m) i)
  stable := by
    intro f g e
    apply exists_congr
    intro i
    exact and_congr_right fun mem => by rw [e _ (Finset.mem_image_of_mem _ mem)]

theorem read_ok (x : Word) (S D : Finset (ID m)) :
    (readSet x S).votes (oracle x D) ↔ ∃ i∈S, i∈D := by
  refine exists_congr (fun i => and_congr_right (fun _ => ?_))
  exact hit _ _ _

theorem number (x : Word) (S : Finset (ID m)) (f : Answer) :
    ((readSet x S).asks f).card=S.card :=
  Finset.card_image_of_injective _ (inspect_inj x)

theorem optimum (ht : 2≤t) (x : Word) (m : ℕ) :
    IsLeast {n | ∃ p : Probe, exactOn p x m t ∧
      ∀ D : Finset (ID m), (p.asks (oracle x D)).card ≤ n} (2^m) := by
  refine ⟨⟨readSet x (Finset.univ : Finset (ID m)),fun D => ?_,fun D => ?_⟩,?_⟩
  · rw [read_ok,amplified ht]
    simp [Finset.Nonempty]
  · rw [number,Finset.card_univ,Fintype.card_fin]
  · rintro n ⟨p,h,le⟩
    exact le_trans (floor ht p h) (le ∅)

end
end VerifierLift.Query
