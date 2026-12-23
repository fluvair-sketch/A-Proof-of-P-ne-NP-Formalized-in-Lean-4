import VLDuoCosts

/-!
The same fixed integer vector must pass both congruences on the
given representative. The arithmetic of the tilt makes the paid
second action correct modulo Q. The sum is correct there as well.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
open PNP Replay Fraction Matrix
open Residue (Z emb proj send paid shared reduce)
open Signal (I w delta)
variable {q t d c h : ℕ} {u : Book 6} {x : Z I}

def agrees (x : Z I) (q : ℕ) (u : Book 6) :=
  send q (u.first.G+u.first.L) x=0 ∧ send q (u.second.G+u.second.L) x=0

theorem weak (a : agrees x q u) : reduce I q x∈shared q u := by
  rw [Residue.exact_alignment]
  exact ⟨x,a,rfl⟩

theorem at_point {A B D : Square 6} (a : paid u.first=A) (b : paid u.second=B)
    (eq : DefectBill.change u.run=D)
    (whole : proj I q ((1-(A+B)) *ᵥ emb I x)=0)
    (part : proj I q (B *ᵥ emb I x)=proj I q (D *ᵥ emb I x)) :
    agrees x q u := by
  have g : send q (1-(A+B)) x=0 := whole
  have v : send q (D-B) x=0 := by
    rw [Residue.sub_send,LinearMap.sub_apply,sub_eq_zero]
    exact part.symm
  rw [agrees,← Residue.relation,← Residue.relation,a,b,DefectBill.first_eq]
  change send q (1-DefectBill.change u.run-A) x=0 ∧ send q (DefectBill.change u.run-B) x=0
  rw [eq,show 1-D-A=1-(A+B)-(D-B) by abel,
    Residue.sub_send,LinearMap.sub_apply,g,v,sub_zero]
  exact ⟨rfl,rfl⟩

namespace Plan
variable (p : Plan q t d h)

theorem input (q t : ℕ) (l : Bool) : basisRow l q ⬝ᵥ emb I (point t)=1 := by
  cases l <;> simp [basisRow,add_dotProduct,smul_dotProduct,(Raw.eval _ _).1,point_at]

theorem response (l : Bool) :
    ∃ v : ℤ, p.rightRow l ⬝ᵥ emb I (point t)=(d:ℝ)+2^q*v := by
  rw [rightRow,add_dotProduct,smul_dotProduct,smul_dotProduct,input,rho_at,
      smul_eq_mul,mul_one,smul_eq_mul]
  exact p.shift

theorem coefficient : ∃ v : ℤ, (d:ℝ)*lambda p.mode h=2^q*(v:ℝ) := by
  cases a : p.mode
  · exact ⟨0,by simp [lambda]⟩
  · obtain ⟨j,y⟩ := p.multiple a
    refine ⟨j,?_⟩
    simp only [lambda,ite_true,mul_comm (d:ℝ)]
    exact_mod_cast y

theorem correct (l : Bool) :
    proj I q (p.Y l *ᵥ emb I (point t))=proj I q ((d:ℝ) • w) := by
  obtain ⟨i,eq⟩ := p.response l
  obtain ⟨j,prod⟩ := p.coefficient
  rw [Y,Fraction.outer,eq,add_smul,map_add,
    project (p.rightHeight l) (show ∃ k : ℤ, (i:ℝ)=k from ⟨_,rfl⟩),add_zero]
  rw [rightCol,smul_add,smul_smul,prod,map_add,
    project (axis0 p.mode) (show ∃ k : ℤ, (j:ℝ)=k from ⟨_,rfl⟩),add_zero]
  cases l with
  | true => rfl
  | false =>
    change proj I q ((d:ℝ) • (w+(2:ℝ)^q • e (3:I)))=_
    rw [smul_add,smul_smul,mul_comm (d:ℝ),map_add,
      project (integer 3) ⟨(d:ℤ),by simp⟩,add_zero]

theorem total (l : Bool) :
    proj I q ((1-(p.X l+p.Y l)) *ᵥ emb I (point t))=0 := by
  cases l with
  | true => rw [p.sum_locked,sub_self,zero_mulVec,map_zero]
  | false =>
    have eq : 1-(p.X false+p.Y false)=Signal.G q+Signal.L q := by
      rw [← p.sum_free];abel
    rw [eq,add_mulVec,Signal.L,smul_mulVec,Fraction.outer,(Raw.eval _ _).1,point_at]
    norm_num
    change send q (Signal.G q) (point t)=0
    rw [(Residue.big (Signal.divisible q)).2,LinearMap.zero_apply]

variable {r : Run 6}

theorem provide (p : Plan q t (c*t) h) (l : Bool) (eq : DefectBill.change u.run=delta c)
    (a : paid u.first=p.X l) (b : paid u.second=p.Y l) : agrees (point t) q u := by
  apply at_point a b eq (p.total l)
  rw [hit]
  exact p.correct _

theorem paid_free (p : Plan q t (c*t) h) (eq : DefectBill.change r=delta c)
    (lte : h≤q) :
    ∃ u : Book 6, u.run=r ∧ Accurate u q ∧ agrees (point t) q u ∧ u.total q≤q*64+h := by
  obtain ⟨i,j,a,b,z⟩ := p.quotes_free lte
  obtain ⟨u,same,x,y,_,_,ok,lo⟩ := honest a b r p.sum_free
    (Signal.divisible q) (Signal.small q)
  exact ⟨u,same,ok,p.provide false (by rw [same,eq]) x y,lo.trans_eq z⟩

theorem paid_locked (p : Plan q t (c*t) h) (eq : DefectBill.change r=delta c) :
    ∃ u : Book 6, u.run=r ∧ Accurate u q ∧ agrees (point t) q u ∧
       u.first.G+u.second.G=0 ∧ u.first.L+u.second.L=0 ∧ u.total q≤q*64+2*h := by
  obtain ⟨a,b⟩ := p.quotes_locked
  obtain ⟨u,same,x,y,g,l,ok,lo⟩ := honest (G:=0) (L:=0) a b r
    (by rw [p.sum_locked,add_zero,add_zero]) (fun _ _ => ⟨0,by simp⟩)
    (by intro i j;rw [Matrix.zero_apply,abs_zero];positivity)
  exact ⟨u,same,ok,p.provide true (by rw [same,eq]) x y,g,l,by omega⟩

end Plan
end
end VerifierLift.Duo
