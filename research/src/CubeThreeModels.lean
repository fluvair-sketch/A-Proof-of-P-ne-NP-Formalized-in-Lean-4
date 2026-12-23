import CubeWireFamily

/-! A uniform explicit promise test versus two forms of access to the
full table of that exact code on that same packet. The theorem does not
supply an implicit table for arbitrary problem instances. -/
namespace KnotRoundTrip.Next.Saturation.Wire
open Complexity Complexity.CircuitCode CoastlineQ.Own BarrierRoundTrip
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

def familyCode (pad : ℕ) (C : RawCircuit) (A : RawCircuit) : Prop :=
  let P := Select.packet Bare.loop pad
  A=center P C ∨ ∃ i, A=branches P C i

def display (pad : ℕ) (C : RawCircuit) (q : Polynomial ℕ) :=
  let p := Shore.page Bare.loop pad
  let P := Select.packet Bare.loop pad
  let rows := Wide.surface Bare.loop pad (branches P C)
  let z := (center P C).encode
  p∈Shore.Q ∧
  (∀ A : RawCircuit, familyCode pad C A →
    Bare.original Bare.loop pad A ∧ A.encode.length=z.length ∧
    readIndex P.w A.encode=readIndex P.w z ∧
    (pair p A.encode∈language ↔ Drop.output (Drop.folded q p A.encode)=1) ∧
    (Read.all (Wide.view p A.encode)=true ↔ Drop.output (Drop.folded q p A.encode)=1)) ∧
  (∀ t, Read.domain rows t ↔ ∃ A, familyCode pad C A ∧ t=Wide.view p A.encode) ∧
  (∀ i k : Wide.Index P.w, Semantic.same p (Wide.row i) (Wide.row k) → i=k) ∧
  (∀ i, Drop.output (Drop.folded q p (branches P C i).encode)=0xd93) ∧
  Drop.output (Drop.folded q p z)=1 ∧
  ∀ d : ℕ, let L := Fin (Shore.width p)
           let K := fun _ : Unit => ZMod 3
           ((∃ R : Raw.Tree (L → Bool), R.depth≤d ∧
             ∀ t, Read.domain rows t → R.run t=Read.all t) ↔ 2^(4*p.length+6)≤d) ∧
           ((∃ R : ExtensionBound.Tree K L, R.depth≤d ∧ ∀ t A,
             Read.domain rows t → OnlineExtension.Extends t A → R.run A=Read.all t) ↔
              2^(4*p.length+6)≤d) ∧
           ((∃ R : ExtensionBound.Tree K L, R.depth≤d ∧ Read.exactOn rows R) ↔ 1≤d)

set_option maxHeartbeats 1100000 in
theorem fixed {q : Polynomial ℕ} (h : Drop.Contract q) (pad : ℕ)
    (large : Wide.cutoff (machine Bare.loop)≤(Shore.page Bare.loop pad).length) :
    ∃ C, display pad C q := by
  let p := Shore.page Bare.loop pad
  let P := Select.packet Bare.loop pad
  obtain ⟨Q,prot⟩ := Bare.protected_loop
  obtain ⟨C,s,fit⟩ := carrier P (Select.codec _ _).fit Q
  obtain ⟨g,formed,positive⟩ := assemble large (prot pad) s fit
  obtain ⟨yes,_,miss,_⟩ := Wide.candidates g h
  obtain ⟨here,others⟩ := public_pair Bare.loop pad C
  have dom : p∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own Bare.loop pad
  have val : Drop.output (Drop.folded q p (center P C).encode)=1 :=
    (Wide.all_iff dom h _).mp ((Wide.universal_table _).mpr fun i => congrFun positive i)
  refine ⟨C,yes,fun A m => ?_,fun t => ?_,fun _ _ => Wide.distinct_meaning g,miss,val,
    fun d => ⟨Wide.boolean g d,Wide.same_field g d⟩⟩
  · rcases m with rfl|⟨i,rfl⟩
    · exact ⟨formed,rfl,rfl,iff_of_true here val,Wide.all_iff dom h _⟩
    obtain ⟨len,pos,no⟩ := others i
    exact ⟨g.codes i,len,pos,iff_of_false no (fun y =>
      (by decide : (0xd93 : BitVec 12)≠1) ((miss i).symm.trans y)),Wide.all_iff dom h _⟩
  constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨_,Or.inl rfl,positive.symm⟩
    exact ⟨_,Or.inr ⟨i,rfl⟩,rfl⟩
  rintro ⟨A,a,rfl⟩
  rcases a with rfl|⟨i,rfl⟩
  · exact .inl positive
  exact .inr ⟨i,rfl⟩

theorem result :
    language∈Complexity.P ∧ ∃ q, Drop.Contract q ∧ ∃ N, ∀ n≥N,
      ∃ pad C, (Shore.page Bare.loop pad).length=n ∧ display pad C q := by
  obtain ⟨q,h⟩ := Shore.contract
  obtain ⟨N,get⟩ := Wide.positive_family
  refine ⟨fp,q,h,max N (Wide.cutoff (machine Bare.loop)),fun n b => ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp b
  obtain ⟨pad,_,_,len,_⟩ := get n lo
  obtain ⟨C,k⟩ := fixed h pad (hi.trans_eq len.symm)
  exact ⟨pad,C,len,k⟩

end
end KnotRoundTrip.Next.Saturation.Wire
