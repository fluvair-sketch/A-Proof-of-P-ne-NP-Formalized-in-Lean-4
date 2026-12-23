import ThirdWide
import PrefixResidual

/-! The bit at N−31 ends the common prefix of widths 2 and 22.
After reading a one there, every accepted continuation of the same
length has exactly the old body and a single final tautology. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT VerifierLift.Count
open scoped Classical
noncomputable section

private theorem place (f : CNF) :
    (Tail.segment (Tail.π0 f) (pad f-5)).length+1=port f := by
  have room := pad_room f
  rw [port,←original,word,pair_length,form,CNF.encode_append,Tail.spell,
    Tail.segment,doubleBits_length]
  simp only [List.length_append,Tail.tag_length,List.length_cons,List.length_replicate,
    CNF.encode_nil,List.length_nil]
  omega

private theorem longEnd (f : CNF) :
    ∃ s, Tail.base f=Tail.segment (Tail.π0 f) (pad f-5)++(true::s) := by
  let z := List.replicate 9 true ++ [false,true,true,false]
  have room := pad_room f
  have split : Tail.tag (pad f)=Tail.tag (pad f-5)++List.replicate 10 true := by
    rw [Tail.tag,Tail.tag,show 2*pad f=2*(pad f-5)+10 by omega,
      List.replicate_add,List.append_assoc,List.append_assoc]
  have front : (form f 0).encode=((Tail.π0 f).encode++Tail.tag (pad f-5))++(true::z) := by
    rw [form,Nat.sub_zero,CNF.encode_append,Tail.spell,split]
    simp only [List.append_assoc,CNF.encode_nil]
    rfl
  refine ⟨true::pair z [true,true],?_⟩
  rw [←original,word,front]
  simp only [pair,delimit,Tail.segment,doubleBits,List.flatMap_append,List.append_assoc]
  rfl

theorem edge (f : CNF) :
    agrees (Tail.base f) (word f 5) (port f) ∧
    tape (Tail.base f) (port f)=Γ.one ∧ tape (word f 5) (port f)=Γ.zero := by
  obtain ⟨_,h⟩ := longEnd f
  have short : ∃ s, word f 5=Tail.segment (Tail.π0 f) (pad f-5)++(false::s) := by
    refine ⟨false::pair [true,true,false] (List.replicate (2+4*5) true),?_⟩
    rw [word,form,CNF.encode_append,Tail.spell,←List.append_assoc]
    simp only [pair,delimit,Tail.segment,doubleBits,List.flatMap_append,List.append_assoc]
    rfl
  obtain ⟨_,k⟩ := short
  exact ⟨common h k (place f),letter h (place f),letter k (place f)⟩

private theorem parseHead {τ : CNF} {z : Bits} {r : ℕ} (legal : τ.Is3CNF)
    (eq : τ.encode=Tail.tag r++(true::z)) :
    ∃ (j : ℕ) (rest : CNF), τ=Tail.taut j::rest ∧ rest.Is3CNF ∧ r<j := by
  cases τ with
  | nil =>
    have size := congrArg List.length eq
    rw [CNF.encode_nil,List.length_nil,List.length_append,List.length_cons] at size
    omega
  | cons c rest =>
    obtain ⟨three,ok⟩ := CNF.is3CNF_cons.mp legal
    rcases c with _|⟨a,_|⟨b,_|⟨l,_|⟨d,more⟩⟩⟩⟩ <;> simp at three
    rw [CNF.encode_cons,Tail.tag,List.append_assoc,List.append_assoc] at eq
    rw [PrefixParse.literal a,PrefixParse.literal (Lit.pos 0)] at eq
    obtain ⟨e,u⟩ := pair_inj eq
    obtain rfl := Lit.encodeRaw_injective e
    rw [PrefixParse.literal b,PrefixParse.literal (Lit.negVar 0)] at u
    obtain ⟨g,v⟩ := pair_inj u
    obtain rfl := Lit.encodeRaw_injective g
    rw [Clause.encode_nil,List.nil_append] at v
    obtain ⟨s,j⟩ := l
    have large := Tail.long_literal (l:=⟨s,j⟩) (r:=r) v
    have sign : s=true := by
      rw [Clause.encode_cons'] at v
      exact (List.cons.inj v).1
    subst s
    exact ⟨j,rest,rfl,ok,large⟩

private theorem emptyTail {τ : CNF} (legal : τ.Is3CNF) (size : τ.encode.length<14) :
    τ=[] := by
  cases τ with
  | nil => rfl
  | cons c rest =>
    have three := legal c (List.mem_cons_self ..)
    have cap := (len_member (φ:=c::rest) (List.mem_cons_self ..)).trans_lt size
    rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨e,more⟩⟩⟩⟩ <;> simp at three
    rw [cost_eq] at cap
    omega

theorem remaining {f : CNF} {y : Bits} (ok : y∈Circuit.closed)
    (len : y.length=(Tail.base f).length) (p : agrees (Tail.base f) y (port f+1)) :
    ∃ h : ℕ, h≤4 ∧ y=word f h := by
  obtain ⟨ψ,n,sy,rfl⟩ := Residual.well_formed ok
  obtain ⟨u,h⟩ := longEnd f
  have b : Tail.segment (Tail.π0 f) (pad f-5)++[true] <+: pair ψ.encode (List.replicate n true) :=
    Tail.prefix_word (u:=u) (by rw [h,List.append_assoc];rfl) len
      (by rw [List.length_append];exact (place f) ▸ p)
  obtain ⟨w,hw⟩ := b
  rw [List.append_assoc] at hw
  obtain ⟨rem,eq,rest⟩ := PrefixParse.peel (x:=(Tail.π0 f).encode++Tail.tag (pad f-5))
    (y:=ψ.encode) (z:=[true]++w) (w:=List.replicate n true) hw
  obtain ⟨z,rfl⟩ : ∃ z : Bits, rem=true::z := by
    cases rem with
    | nil => change true::w=false::true::List.replicate n true at rest;cases rest
    | cons b rem =>
      rw [pair_cons_eq] at rest
      exact ⟨rem,by rw [←(List.cons.inj rest).1]⟩
  rw [List.append_assoc] at eq
  obtain ⟨τ,rfl,v⟩ := PrefixParse.formula (Tail.legal f) sy eq.symm
  have t : τ.Is3CNF := fun c hc => sy c (List.mem_append_right _ hc)
  obtain ⟨j,ρ,rfl,g,gt⟩ := parseHead t v.symm
  rw [←original,word,form,pair_length,pair_length,CNF.encode_append,CNF.encode_append,
    Tail.spell,Tail.spell] at len
  simp only [List.length_append,Tail.tag_length,List.length_cons,List.length_replicate,
    CNF.encode_nil,List.length_nil] at len
  have nil := emptyTail g (by omega)
  subst ρ
  rw [CNF.encode_nil,List.length_nil] at len
  refine ⟨pad f-j,by omega,?_⟩
  rw [word,form,show pad f-(pad f-j)=j by omega,show n=2+4*(pad f-j) by omega]

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.edge
#print axioms Elevator.Third.Wide.remaining
