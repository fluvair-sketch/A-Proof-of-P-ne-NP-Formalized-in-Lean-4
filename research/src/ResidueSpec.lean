import OracleFixed

/-! Oracle verifier counting, defined on distinct finite certificate
words in a polynomial interval. Modulus zero is ordinary positivity.
A deterministic oracle computation counts by its empty certificate.
This definition does not count random tapes or syntax parse trees. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

def choices (lo hi : Polynomial ℕ) (x : W) :=
  keySet (hi.eval x.length) (fun v => lo.eval x.length≤v.length)
def total (lo hi : Polynomial ℕ) (x : W) (t : W → Prop) :=
  ((choices lo hi x).filter t).card
def modClass (m : ℕ) (A : BooleanOracle) : Set Language :=
  {L | ∃ V∈det A, ∃ g∈FP, ∃ lo hi : Polynomial ℕ, ∀ x : W, x∈L ↔
    total lo hi x (fun v => g (pair x v)∈V) % m ≠ 0}

theorem choose {a b : Polynomial ℕ} {v : W} :
    v∈choices a b x ↔ a.eval x.length≤v.length ∧ v.length≤b.eval x.length :=
  mem_keySet.trans and_comm

theorem counted (a b : Polynomial ℕ) (x : W) (t : W → Prop) :
    total a b x t%0 ≠ 0 ↔ ∃ v : W,
      a.eval x.length≤v.length ∧ v.length≤b.eval x.length ∧ t v := by
  rw [Nat.mod_zero,total,←Nat.pos_iff_ne_zero,card_pos,Finset.Nonempty]
  simp only [mem_filter,choose,and_assoc]

theorem existential (A : BooleanOracle) : modClass 0 A=nondet A := by
  ext L
  simp only [modClass,nondet,Set.mem_ofPred_eq,counted]

theorem includes (A : BooleanOracle) (m : ℕ) (p : 1<m) : det A⊆modClass m A := by
  intro L h
  refine ⟨_,h,_,pairFst_mem_FP,0,0,fun v => ?_⟩
  have e : choices 0 0 v={[]} := by ext a;simp [choose]
  rw [total,e,filter_singleton,pairFst_pair]
  by_cases t : v∈L <;> simp [t,Nat.mod_eq_of_lt p]

def score (A : BooleanOracle) (D : Spec) (x : W) :=
  total D.lo D.hi x (fun v => test D.verifier A (D.pre.val (pair x v))=true)
def opcode (b : Bool) : ℕ := if b then 3 else 0
def answer (A : BooleanOracle) (D : Spec) (b : Bool) (x : W) :=
  decide (score A D x % opcode b ≠ 0)

theorem compiled {m : ℕ} {L : Language} (k : L∈modClass m A) :
    ∃ D : Spec, ∀ x, x∈L ↔ score A D x % m ≠ 0 := by
  obtain ⟨V,v,g,c,a,b,f⟩ := k
  obtain ⟨j,t⟩ := OracleControl.from_det A v
  let d : Spec := ⟨j,⟨g,c⟩,a,b⟩
  refine ⟨d,fun x => ?_⟩
  have e : (fun u => g (pair x u)∈V)=
      (fun u => test j A (g (pair x u))=true) := funext fun _ => propext (t _).symm
  rw [f,e];rfl

theorem exact_query (A : BooleanOracle) (D : Spec) (x : W) :
    answer A D false x=true ↔ accepts A D x := by
  rw [answer,decide_eq_true_eq,score,show opcode false=0 from rfl,counted]
  rfl

theorem agree {a b : Polynomial ℕ} {p q : W → Prop}
    (t : ∀ v∈choices a b x, p v ↔ q v) :
    total a b x p=total a b x q := by
  rw [total,total,Finset.filter_congr t]

theorem local_score (h : ∀ y : W, y.length<size D x → A y=B y) :
    score A D x=score B D x := by
  apply agree
  intro v m
  rw [OracleControl.local_test (A:=A) (B:=B) (j:=D.verifier) (z:=D.pre.val (pair x v))
    (fun w u => h w (u.trans_le (OracleControl.ceiling (choose.mp m).2)))]

end
end KnotRoundTrip.Next.Residue
