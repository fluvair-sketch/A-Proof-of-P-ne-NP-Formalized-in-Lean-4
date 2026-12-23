import PivotFields

/-! Combinatorial test for the active writer. The five scalar
fields and the slot tests are read from the old, unpadded row. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {x y z p r c : Bits} {d j k t w u b : ℕ} {D : TMDesc}

open CoastlineQ.Quant (Packet)
def shape (w : ℕ) {D : TMDesc} (b : D.toTM.Q) (t : ℕ) (m : Coast.Native.Meta D.toTM.Q)
    (a : Coast.Native.Addr) (v : CoastlineQ.NativeJoin.Old) :=
  Coast.Native.consistentB (Coast.Native.extendAddr m a) v=true ∧
    (Coast.Native.distinctB a=true ∧ ∃ i, a i=.out 1) ∧
    m.state=b ∧ m.outHead=1 ∧ 0<t ∧ t<2^(w-1)

theorem physical (b : D.toTM.Q) (g : D.w<w) :
    tag D.w b.val w r ↔ ∃ t m a v,
    Coast.Native.decodeTrialBits w (Coast.Native.nativeTrialDecodeState D) r=
      some (.closure t m a v) ∧ shape (D:=D) w b t m a v := by
  have eq (t) (m : Meta D.toTM.Q) (a : Fin 2 → Writable) (v : Fin 2 ⊕ Bool → Γ)
      (p : decodeTrialBits w (nativeTrialDecodeState D) r=some (.closure t m a v)) :
      tag D.w b.val w r ↔ shape (D:=D) w b t (metadata m) (address ∘ a) v := by
    rw [test b g p,agrees,target,distinct,shape]
    have y : (∃ i, (address ∘ a) i=Coast.Native.Writable.out 1) ↔ ∃ i, a i=.out 1 := by
      apply exists_congr
      intro i
      exact ⟨fun h => injective (show address (a i)=address (.out 1) from h),fun h => by
        rw [Function.comp_apply,h];rfl⟩
    rw [y];rfl
  constructor
  · intro h
    obtain ⟨t,m,a,v,e⟩ := (rawStepTagOK_exact D w 2 r).mp h.1
    refine ⟨t,metadata m,address ∘ a,v,?_,(eq t m a v e).mp h⟩
    rw [←decode,e];rfl
  rintro ⟨t,m,a,v,p,q⟩
  rw [←decode] at p
  cases h : decodeTrialBits (k:=2) w (nativeTrialDecodeState D) r with
  | none => rw [h] at p;cases p
  | some z =>
    rw [h] at p
    cases z with
    | initial | forbid => cases p
    | closure j m₀ a₀ v₀ =>
      have u : Coast.Native.Trial.closure j (metadata m₀) (address ∘ a₀) v₀ =
          Coast.Native.Trial.closure t m a v := Option.some.inj p
      obtain ⟨rfl,rfl,rfl,rfl⟩ := Coast.Native.Trial.closure.inj u
      exact (eq _ _ _ _ h).mpr q

variable {P : Packet} {F : Verdict.Rule P.D.toTM}
open CoastlineQ.Quant.Staged (contents)
theorem writes_one {m : Coast.Native.Meta P.D.toTM.Q} (h : Cut.Author F) (e : m.state=F.hot)
    (out : m.outHead=1) (a : Coast.Native.Addr) (v : CoastlineQ.NativeJoin.Old) :
    Coast.Native.dangerB a (contents P m a v)=true ↔ ∃ i, a i=.out 1 := by
  rw [Coast.Native.dangerB_correct]
  refine ⟨fun ⟨i,u,_⟩ => ⟨i,u⟩,?_⟩
  rintro ⟨i,u⟩
  refine ⟨i,u,?_⟩
  rw [contents]
  rw [u,Coast.Native.nextCell,ite_eq_left ⟨by omega,out.symm⟩,e]
  exact (h.2 _ _ _).2

theorem marks (q : Coast.Native.Negative P.D P.w P.d P.cfg)
    (state : P.state=Coast.Native.nativeTrialDecodeState P.D)
    (span : P.d=2^(P.w-1)) (a : Cut.Author F) (r : Bits) :
    tag P.D.w F.hot.val P.w r ↔ Cut.ghost P F 0 r := by
  rw [physical _ q.stateFits,←state,syntactic q a]
  constructor
  · rintro ⟨t,m,b,v,d,u,⟨p,k⟩,e,h,z,l⟩
    have len : r.length=Coast.Native.trialBitLength 2 P.w := by
      by_contra w;simp [Coast.Native.decodeTrialBits,w] at d
    exact ⟨t,z,m,b,v,d,⟨l.trans_eq span.symm,fun g => a.1 (e.symm.trans g),p,u⟩,e,h,
      (writes_one a e h _ _).mpr k,len⟩
  rintro ⟨t,z,m,b,v,d,⟨l,_,p,u⟩,e,h,k,_⟩
  exact ⟨t,m,b,v,d,u,⟨p,(writes_one a e h _ _).mp k⟩,e,h,z,l.trans_eq span⟩

end
end KnotRoundTrip.Next.Shore.Pivot
