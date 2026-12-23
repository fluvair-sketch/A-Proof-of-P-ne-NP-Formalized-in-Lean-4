import MaskImage
import OneWord

/-! # A reverse test on one particular solver image per original site -/
namespace SolverImage
open GateSelf
open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)
open Complexity.SAT.ThreeSAT (Witness)

variable {n k : ℕ}

/-- One formula before all masks; one reader before formulas, masks and the
terminal observations. Only the candidate replacement changes. -/
theorem two_images {r : Reader} (hr : Correct r) (s : Site n 1 k) :
    ∃ x : Word, Represents s x ∧
    Function.Injective (@selected (k+1) r x) ∧ Function.Injective (@backup (k+1) r x) ∧
    (∀ a : Wire k, Live x (mask a) ∧ Witness x (selected r x a) ∧ Witness x (backup r x a)) ∧
    (∀ a b : Wire k, selected r x a = backup r x b ↔ a=b ∧
      ∀ v, (s.bypass a).run v 0 = s.original.run v 0) ∧
    (Disjoint (Set.range (@selected (k+1) r x)) (Set.range (@backup (k+1) r x)) ↔
       ¬ s.Replaceable (Site.verified s.original.own)) := by
  obtain ⟨x,rep⟩ := single_formula s
  obtain ⟨inj1,inj2⟩ := injections (k+1) r x
  refine ⟨x,rep,inj1,inj2,?_,?_,disjoint_iff hr rep⟩
  · intro a
    obtain ⟨h,g⟩ := live_pair hr rep a
    exact ⟨h.live,h.full.1,g.full.1⟩
  · intro a b
    rw [diagonal hr rep]
    have hb : ¬ Bad s a ↔ ∀ v, (s.bypass a).run v 0 = s.original.run v 0 := by
      simp [Bad]
    rw [hb]

/-- On an indispensable gate all backup witnesses are expelled together;
the projection still recovers each distinct mask. The output is NOT the
Boolean verdict of a reader but a selected full witness. -/
theorem frozen_reader (he : Complexity.P = Complexity.NP) :
    ∃ r : Reader, Correct r ∧ ∀ n d, ∃ C : Net 1 (n+d),
      OwnReader.Minimal (OwnReader.slice r n d) C ∧
      ∀ i, i<C.cost → ∃ k, ∃ s : Site (n+d) 1 k, s.original = C ∧ s.pre.len = i ∧
        ∃ x : Word, Represents s x ∧
          Function.Injective (@backup (k+1) r x) ∧
          (∀ a : Wire k, Live x (mask a) ∧ backup r x a ∈ image x (k+2) ∧
             backup r x a ∉ image x (k+1)) ∧
          Disjoint (Set.range (@selected (k+1) r x)) (Set.range (@backup (k+1) r x)) ∧
          ∃ S : Finset (Vec (n+d)), S.card ≤ k+2 ∧ s.Cert (Site.verified s.original.own) S := by
  obtain ⟨r,hr,all⟩ := OwnReader.from_collapse he
  refine ⟨r,hr,fun n d => ?_⟩
  obtain ⟨C,hc,sites⟩ := all n d
  refine ⟨C,hc,fun i hi => ?_⟩
  obtain ⟨k,s,hs,len,fail⟩ := sites i hi
  obtain ⟨x,rep,_,inj,live,diag,_⟩ := two_images hr s
  have bad (a : Wire k) : Bad s a := by
    obtain ⟨v,no⟩ := (fail a).2
    exact ⟨v,by rw [hs,hc.1];exact no⟩
  have apart : Disjoint (Set.range (@selected (k+1) r x)) (Set.range (@backup (k+1) r x)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,e⟩
    exact ((diagonal hr rep a b).mp e.symm).2 (bad a)
  refine ⟨k,s,hs,len,x,rep,inj,?_,apart,(short_certificate hr rep).mp apart⟩
  intro a
  have h := retained hr rep a
  exact ⟨(live a).1,h.1,fun keep => h.2.mp keep (bad a)⟩

/-- If two *actual trial-zero questions* have the same signature, that
signature cannot retain one fallback and eliminate the other. -/
theorem native_invariant {r : Reader} (hr : Correct r) {x : Word} {s : Site n 1 k}
    (rep : Represents s x) (a b : Wire k)
    (same : key r.level x (mask a ++ [false]) = key r.level x (mask b ++ [false])) :
    Bad s a ↔ Bad s b := by
  have eq := congrArg r.decode same
  have h : r.answers x (mask a ++ [false]) = r.answers x (mask b ++ [false]) := eq
  rw [← (rep a).2,← (rep b).2,← hr,← hr,h]
end SolverImage
