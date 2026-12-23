import CubeNeedleTable

/-! The promise contains only full raw truth tables of short, legal
circuits on one actual positive packet. The decision is the single
projected K15 candidate test. It is not the outer existential decision. -/
namespace KnotRoundTrip.Next.Saturation.Wide
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own BarrierRoundTrip Drop
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
variable {j pad : ℕ} {M : TM j} {C : RawCircuit}
variable {D : Index (Shore.span M pad) → RawCircuit} {q : Polynomial ℕ}

theorem candidates (g : Family M pad C D) (h : Contract q) :
    let p := Shore.page M pad
    p∈Shore.Q ∧ output (folded q p C.encode)=1 ∧
      (∀ i, output (folded q p (D i).encode)=0xd93) ∧
      (∀ t, Read.domain (surface M pad D) t →
        ∃ A, Bare.original M pad A ∧ t=view p A.encode ∧
          (Read.all t=true ↔ output (folded q p A.encode)=1)) := by
  let p := Shore.page M pad
  have dom : p∈Shore.dom := PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  have e : Read.all (view p C.encode)=true := by
    rw [show view p C.encode=_ from g.all]
    exact (universal_table _).mpr (fun _ => rfl)
  have accepted := (all_iff dom h _).mp e
  have full := (ordinary h p _).mp accepted
  refine ⟨(Shore.original _).mpr ⟨dom,_,g.base.2,full.2⟩,accepted,fun i => ?_,fun t u => ?_⟩
  · have neg : ¬Crossing.Full p (D i).encode := by
      intro yes
      have a := (all_iff dom h _).mpr ((ordinary h p _).mpr yes)
      exact Bool.false_ne_true ((Read.different (disjoint g) i).symm.trans a)
    rw [cellwise h,decide_eq_true neg]
    exact words.2
  rcases u with rfl|⟨i,rfl⟩
  · exact ⟨C,g.base,g.all.symm,by rw [←g.all];exact all_iff dom h _⟩
  exact ⟨_,g.codes i,rfl,all_iff dom h _⟩

theorem exponent (M : TM j) (pad : ℕ) :
    Fintype.card (Index (Shore.span M pad))=2^(4*(Shore.page M pad).length+6) := by
  rw [count,Shore.time_level]
  exact congrArg (fun d : ℕ => 2^d) (by omega)

theorem boolean (g : Family M pad C D) (d : ℕ) :
    (∃ R : Raw.Tree (Fin (Shore.width (Shore.page M pad)) → Bool),
      R.depth≤d ∧ ∀ t, Read.domain (surface M pad D) t → R.run t=Read.all t) ↔
      2^(4*(Shore.page M pad).length+6)≤d := by
  rw [←exponent]
  exact Read.exact (disjoint g) d

theorem algebraic (g : Family M pad C D)
    {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (i : ι) (d : ℕ) :
    (∃ R : ExtensionBound.Tree K (Fin (Shore.width (Shore.page M pad))), R.depth≤d ∧
      ∀ t P, Read.domain (surface M pad D) t → OnlineExtension.Extends t P →
        R.run P=Read.all t) ↔ 2^(4*(Shore.page M pad).length+6)≤d := by
  rw [←exponent]
  exact Read.fields (disjoint g) i d

theorem positive_family :
    ∃ n₀, ∀ n≥n₀, ∃ pad C D,
      (Shore.page Bare.loop pad).length=n ∧ Family Bare.loop pad C D := by
  obtain ⟨N,h⟩ := Cylinder.each Bare.loop 0
  refine ⟨max N (cutoff (machine Bare.loop)),fun n big => ?_⟩
  obtain ⟨l,r⟩ := max_le_iff.mp big
  obtain ⟨fit,all⟩ := h _ l
  have count := (Cylinder.fraction Bare.loop n fit).2.1
  obtain ⟨p,m⟩ := Finset.card_pos.mp (count.symm ▸ Nat.two_pow_pos _ :
    0<(Cylinder.block Bare.loop n).card)
  obtain ⟨pad,_,eq⟩ := all p m
  have len : (Shore.page Bare.loop pad).length=n :=
    (congrArg List.length eq).trans ((Coast.Native.words_iff ..).mp ((Cylinder.fraction _ _ fit).1 m))
  obtain ⟨C,s⟩ := loop pad (r.trans_eq len.symm)
  obtain ⟨D,g⟩ := manufacture s
  exact ⟨pad,C,D,len,g⟩

end
end KnotRoundTrip.Next.Saturation.Wide
