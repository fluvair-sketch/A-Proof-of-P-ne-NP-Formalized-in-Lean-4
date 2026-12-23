import VLFirst

/-! Permuting within each clause leaves the size and the truth of the
formula for every assignment unchanged. When a solution is given, the
permutation can put one of its true literals first in each clause. -/
namespace VerifierLift.First
noncomputable section
open Complexity Complexity.SAT
open Source (Word)
open scoped Classical
variable {φ ψ : CNF} {w : Word}

def Leads (w : Word) (φ : CNF) : Prop :=
  ∀ c ∈ φ, ∃ l : Lit, ∃ t, c = l::t ∧ Assignment.get w l.var = l.sign

def Shuffled (φ ψ : CNF) : Prop := List.Forall₂ List.Perm φ ψ

theorem read_valid (lead : Leads w φ) (c : Clause) (hc : c ∈ φ) :
    Clause.eval (assignment φ.encode) c = true := by
  obtain ⟨⟨sign,i⟩,t,rfl,eq⟩ := lead c hc
  change Assignment.get w i = sign at eq
  have le : i ≤ φ.encode.length := by
    have size := Count.len_member hc
    simp only [Count.cost,Clause.length_encode,List.foldr_cons,Lit.encodeRaw_length] at size
    omega
  have same : Assignment.get (assignment φ.encode) i = sign := by
    cases sign with
    | true => exact (query φ i le).mpr ⟨t,hc⟩
    | false =>
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨u,mem⟩ := (query φ i le).mp yes
      obtain ⟨l,_,h,hit⟩ := lead _ mem
      have e : (⟨true,i⟩ : Lit) = l := (List.cons.inj h).1
      subst l
      exact Bool.false_ne_true (eq.symm.trans hit)
  simp [Clause.eval,Lit.eval,same]

theorem leader (legal : φ.Is3CNF) (lead : Leads w φ) :
    ThreeSAT.Witness φ.encode (assignment φ.encode) := by
  exact ⟨⟨φ,rfl,by simp [assignment],List.all_eq_true.mpr (read_valid lead)⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr legal⟩

theorem reorder (sat : CNF.eval w φ = true) : ∃ ψ, Shuffled φ ψ ∧ Leads w ψ := by
  induction φ with
  | nil => exact ⟨[],.nil,by simp [Leads]⟩
  | cons c φ ih =>
    rw [CNF.eval_cons,Bool.and_eq_true] at sat
    obtain ⟨ψ,rest,lead⟩ := ih sat.2
    obtain ⟨l,mem,yes⟩ := List.any_eq_true.mp sat.1
    obtain ⟨u,v,eq⟩ := List.append_of_mem mem
    have h : c.Perm (l::(u++v)) := eq ▸ List.perm_middle
    refine ⟨(l::(u++v))::ψ,.cons h rest,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|p
    · exact ⟨l,_,rfl,by simpa [Lit.eval] using yes⟩
    · exact lead d p

theorem length_clause {c d : Clause} (h : List.Perm c d) :
    c.encode.length = d.encode.length := by
  induction h with
  | nil => rfl
  | cons a p ih =>
    simp only [Clause.encode_cons,List.length_append,ih]
  | swap a b c =>
    simp only [Clause.length_encode,List.foldr_cons]
    omega
  | trans _ _ h k => exact h.trans k

theorem invariant (h : Shuffled φ ψ) :
    φ.encode.length = ψ.encode.length ∧ (φ.Is3CNF ↔ ψ.Is3CNF) ∧
      ∀ z, CNF.eval z φ = CNF.eval z ψ := by
  induction h with
  | nil => exact ⟨rfl,Iff.rfl,fun _ => rfl⟩
  | @cons c d φ ψ perm _ ih =>
    obtain ⟨len,legal,all⟩ := ih
    refine ⟨?_,?_,fun z => ?_⟩
    · simp only [CNF.encode_cons,List.length_append,length_clause perm,len]
    · simp only [CNF.is3CNF_cons,perm.length_eq,legal]
    · have eq : Clause.eval z c = Clause.eval z d := by
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval,List.any_eq_true,perm.mem_iff]
      rw [CNF.eval_cons,CNF.eval_cons,eq,all]

theorem same_witness (h : Shuffled φ ψ) (w : Word) :
    ThreeSAT.Witness φ.encode w ↔ ThreeSAT.Witness ψ.encode w := by
  have form (c : CNF) : ThreeSAT.Witness c.encode w ↔
      w.length ≤ c.encode.length+1 ∧ CNF.eval w c = true ∧ c.Is3CNF := by
    constructor
    · rintro ⟨⟨f,e,s,ok⟩,legal⟩
      have eq := CNF.encode_injective e
      subst f
      exact ⟨s,ok,(ThreeSAT.Syntax.encode_mem_language_iff _).mp legal⟩
    · rintro ⟨lim,yes,good⟩
      exact ⟨⟨_,rfl,lim,yes⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr good⟩
  obtain ⟨len,syn,eq⟩ := invariant h
  rw [form,form,len,syn,eq]

end
end VerifierLift.First
