import CubeWireRead

/-! The all-true control omits an inactive duplicate pair. Its literal
comparison has exactly the same structure as every active omission.
Each member is an actual original code, with the same length, price
limit and sign-bit position. -/
namespace KnotRoundTrip.Next.Saturation.Wire
open Complexity Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {P : Packet} {C D : RawCircuit} {Q : P.D.toTM.Q → Prop} {n : ℕ}

def branches (P : Packet) (C : RawCircuit) (i : Wide.Index P.w) :=
  edited P C (Wide.target i)
def center (P : Packet) (C : RawCircuit) := edited P C duplicatePair

def sized (P : Packet) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧ C.length≤2+Bare.overhead P.D*(P.w+1+1)

theorem price (small : sized P C) (span : P.w=2*n+3)
    (large : Wide.cutoff P.D≤n) (a : Addr) :
    (edited P C a).encode.length≤n^3 := by
  apply Wide.paid P span large _ (works small.1 a).1
  have l : (Wide.before P a).length=width P.w := fixed ..
  rw [edited,size,l]
  have := small.2
  omega

theorem carrier (P : Packet) (fit : P.D.w<P.w) (q : P.D.toTM.Q → Prop) :
    ∃ C, sized P C ∧ Bare.Controls P q C := by
  obtain ⟨B,⟨wf,fee⟩,ctrl,_⟩ := Bare.compile P q 0 0 (Nat.zero_le _) fit
    (Nat.two_pow_pos _) (Byte.tiny false) (Byte.formed false P.w).1
  unfold Bare.budget at fee
  rw [pow_zero] at fee
  exact ⟨B,⟨wf,fee⟩,ctrl⟩

theorem no_change (safe : Bare.Protection P Q) (ctrl : Bare.Controls P Q C)
    (fit : P.D.w<P.w) (room : Head.room P) (small : sized P C) (r : W) :
    clears P.D P.w P.d P.cfg P.state (center P C) r :=
  duplicate safe ctrl small.1 room fit duplicatePair
    (fun inject => (by decide : (0 : Fin 2)≠1) (inject rfl)) (fun _ => Nat.zero_le _) r

variable {j pad : ℕ} {M : TM j}

theorem assemble (big : Wide.cutoff (machine M)≤(Shore.page M pad).length)
    {Q : (machine M).toTM.Q → Prop} (protection : Bare.Protection (Select.packet M pad) Q)
    (s : sized (Select.packet M pad) C) (ctrl : Bare.Controls (Select.packet M pad) Q C) :
    let p := Shore.page M pad
    let U := Select.packet M pad
    Wide.Family M pad C (branches U C) ∧
    Bare.original M pad (center U C) ∧ Wide.view p (center U C).encode=fun _ => true := by
  let p := Shore.page M pad
  let U := Select.packet M pad
  have fit := (Select.codec M pad).fit
  have w : U.w=2*p.length+3 := Shore.time_level M pad
  have room := Select.space M pad
  have base : Bare.original M pad C :=
    ⟨s.1,Wide.paid U w big ((s.2.trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)) s.1⟩
  have fee (a : Addr) : Bare.original M pad (edited U C a) :=
    ⟨(works (P:=U) s.1 a).1,price s w big a⟩
  refine ⟨⟨base,?_,fun _ => fee _,?_,fun _ => (works s.1 _).2⟩,fee _,?_⟩
  · funext x
    exact decide_eq_true ((Head.test_iff M pad C _).mpr (Bare.pass protection ctrl _))
  · intro i r
    have ext := Wide.detects (P:=U) room fit protection ctrl
      (works s.1 (Wide.target i)).2 (Wide.legal i).1 (Wide.legal i).2 r
    exact (not_congr (Head.test_iff M pad _ _)).trans ext
  funext x
  exact decide_eq_true ((Head.test_iff M pad _ _).mpr (no_change protection ctrl fit room s _))

theorem public_pair (M : TM j) (pad : ℕ) (C : RawCircuit) :
    let p := Shore.page M pad
    let U := Select.packet M pad
    let a := (center U C).encode
    pair p a∈language ∧
      ∀ i, let y := (branches U C i).encode
           y.length=a.length ∧ readIndex U.w y=readIndex U.w a ∧ pair p y∉language := by
  let U := Select.packet M pad
  have time : 2*(Shore.page M pad).length+3=U.w := (Shore.time_level _ _).symm
  simp only [language,Set.mem_ofPred_eq,printed,pairFst_pair,pairSnd_pair,time]
  refine ⟨?_,fun i => ⟨(prices U C _ _).1,(prices U C _ _).2,?_⟩⟩
  · rw [show (center U C).encode[readIndex U.w (center U C).encode]?=some true
      from center_read U C];rfl
  rw [show (branches U C i).encode[readIndex U.w (branches U C i).encode]?=some false
      from altered_read U C i]
  exact Bool.false_ne_true

end
end KnotRoundTrip.Next.Saturation.Wire
