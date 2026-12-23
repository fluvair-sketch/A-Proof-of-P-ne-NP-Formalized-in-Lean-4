import CubeMaskTruth

/-! The literal failure set of a printed mask. On work/output address
pairs the first w address bits hold a padded assignment. A pair is
legal for every possible assignment, including the all-zero word. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.SAT Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {D : TMDesc} {P : Packet} {C : RawCircuit} {Q : P.D.toTM.Q → Prop}
variable {w j pad : ℕ} {M : TM j} {x : W} {φ : CNF}

theorem padded (l : x.length≤w) :
    ∃ i : Wide.Index w, Nat.toBits w i.1.val=x++List.replicate (w-x.length) false := by
  let a := x++List.replicate (w-x.length) false
  have len : a.length=w := by unfold a;rw [List.length_append,List.length_replicate];omega
  have k := Nat.fromBits_lt_pow_length a
  rw [len] at k
  refine ⟨(⟨Nat.fromBits a,k⟩,⟨0,Nat.two_pow_pos _⟩),?_⟩
  have p := Nat.toBits_fromBits a
  rw [len] at p
  exact p

theorem recognized (shape : φ.Is3CNF) (i : Wide.Index w) :
    enabled w φ.encode (Wide.target i) ↔ CNF.eval (Nat.toBits w i.1.val) φ=true :=
  ⟨fun g => (Shore.Pick.read_all shape (Shore.Pick.sufficient φ) _).mp g.2.2,
    fun h => ⟨rfl,rfl,(Shore.Pick.read_all shape (Shore.Pick.sufficient φ) _).mpr h⟩⟩

variable {q : (machine M).toTM.Q → Prop}
theorem native (safe : Bare.Protection (Select.packet M pad) q)
    (g : realizes (Select.packet M pad) C q (enabled (Shore.span M pad) x)) (r : W) :
    ¬demand (Shore.page M pad) C.encode r ↔
      dropped (Select.packet M pad) (enabled (Shore.span M pad) x) r :=
  (not_congr (Head.test_iff M pad _ _)).trans (criterion safe g r)

theorem exact (shape : φ.Is3CNF) (safe : Bare.Protection (Select.packet M pad) q)
    (large : φ.encode.length≤(Shore.page M pad).length)
    (g : realizes (Select.packet M pad) C q (enabled (Shore.span M pad) φ.encode)) :
    let p := Shore.page M pad
    (∀ r, ¬demand p C.encode r → Aliases.init p r) ∧
    (∀ i : Wide.Index (Shore.span M pad), ¬demand p C.encode (Wide.row i) ↔
      CNF.eval (Nat.toBits (Shore.span M pad) i.1.val) φ=true) ∧
    (φ.Satisfiable ↔ ¬Coast.Good Shore.body Shore.width p C.encode) := by
  let P := Select.packet M pad
  let p := Shore.page M pad
  have fields (i : Wide.Index (Shore.span M pad)) :=
    (native safe g (Wide.row i)).trans ((spelling P i).trans (recognized shape i))
  refine ⟨fun r bad => ?_,fields,?_,?_⟩
  · obtain ⟨a,wire,_⟩ := (native safe g r).mp bad
    have dom : p∈Shore.dom :=
      PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
    have time : Aliases.clock p=P.w := (Aliases.clock_width dom).trans (Shore.time_level M pad).symm
    change Aliases.init p r
    rw [Aliases.init,time]
    exact Aliases.encoded (machine M) wire
  · intro yes good
    obtain ⟨u,len,eval⟩ := (CNF.satisfiable_iff_short_witness φ).mp yes
    have enough : u.length≤Shore.span M pad := by
      have b := CNF.maxVar_le_encode_length φ
      rw [Shore.time_level];omega
    obtain ⟨i,h⟩ := padded enough
    have e := (fields i).mpr (by rw [h,CNF.eval_append_replicate_false,eval])
    exact e (good _ ((Head.frame_size _ _ _).trans (Shore.packet_length _ _).symm))
  intro bad
  by_contra none
  apply bad
  intro r _
  by_contra off
  obtain ⟨a,_,_,_,_,proof⟩ := (native safe g r).mp off
  exact none ⟨_,(Shore.Pick.read_all shape (Shore.Pick.sufficient φ) _).mp proof⟩

end
end KnotRoundTrip.Next.Saturation.Mask
