import JProduct
import GWeave

/-! Closing a stack of e copies of a fourfold commutator gives
quadratic, not linear, leading weight. The signed entry of the
unitriangular evaluation is e; Jones starts at −48 e². -/
namespace KnotRoundTrip.Next.Jones.Laurent.Stack
open Five
open scoped Classical
noncomputable section

abbrev R := L
abbrev A := ground.A
def p : Point R A Op := ground.point
def q : Trace R A := ground.close
def raw (x : Aˣ) := q.f x.val-q.f 1
def grade (x : Aˣ) (k : ℤ) := lead p 4 x (k • start)
def form (x : Aˣ) (k : ℤ) := grade x k ∧ Coefficient (raw x) (-48*k^2)
variable {x y : Aˣ} {k l : ℤ}

theorem rise (a : grade x k) (b : grade y l) : grade (x*y) (k+l) := by
  obtain ⟨u,e,h⟩ := a
  obtain ⟨v,f,g⟩ := b
  refine ⟨u+v+p.t^4 • (u*v),?_,?_⟩
  · rw [Units.val_mul,e,f,add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,
        smul_add,smul_add]
    abel
  rw [map_add,map_add,h,g,show p.t^4=p.t*p.t^3 by ring,mul_smul,p.drop,
    add_zero,add_zsmul]

theorem back (a : grade x k) : grade x⁻¹ (-k) := by
  have z := inverse a (by decide)
  obtain ⟨u,e,h⟩ := a
  refine ⟨-(u*↑x⁻¹),?_,?_⟩
  · have r : (x:A)-1=p.t^4 • u := by rw [e,add_sub_cancel_left]
    rw [smul_neg,←smul_mul_assoc,←r,sub_mul,one_mul,Units.mul_inv]
    abel
  rw [map_neg,map_mul,h,z,mul_one,neg_smul]

theorem factor (n : ℤ) (v : Op) : tr (n • v)=n*tr v := by
  have f (i : Basis) : diagonal (n • v) i=n*diagonal v i := by
    unfold diagonal;simp
  simp only [tr,both,f,mul_add]

theorem cross (a : grade x k) (b : grade y l) :
    Coefficient (q.f ((x.val-1)*(y.val-1))) (-96*k*l) := by
  obtain ⟨u,h,s⟩ := a
  obtain ⟨v,e,g⟩ := b
  refine ⟨2*q.f (u*v),?_,?_⟩
  · rw [h,e,add_sub_cancel_left,add_sub_cancel_left,smul_mul_assoc,mul_smul_comm,
      smul_smul,q.scale,show p.t=t from rfl,show t^8=t^4*t^4 by ring]
    ring
  have at0 : eval (q.f (u*v))= -tr (p.at0 (u*v)) := ground.compatibility _
  have two : eval 2=2 := by rw [show (2:L)=1+1 from one_add_one_eq_two.symm,map_add,map_one];rfl
  have product : (k • start)*(l • start)=k • (l • (start*start)) := by
    apply AddMonoidHom.ext
    intro v
    change k • (start (l • start v))=k • (l • start (start v))
    rw [map_zsmul]
  rw [map_mul,two,at0,map_mul,s,g,product,factor,factor,actual];ring

theorem value (x y : Aˣ) : raw (x*y)=raw x+raw y+q.f ((x.val-1)*(y.val-1)) := by
  rw [raw,raw,raw,Units.val_mul,sub_mul,mul_sub,one_mul,mul_one,q.sub,q.sub,q.sub]
  abel

theorem join (a : form x k) (b : form y l) : form (x*y) (k+l) := by
  refine ⟨rise a.1 b.1,?_⟩
  rw [value,show -48*(k+l)^2= -48*k^2+ -48*l^2+ -96*k*l by ring]
  exact plus (plus a.2 b.2) (cross a.1 b.1)

theorem stem {D B : Type} [CommRing D] [Ring B] [Algebra D B] (m : Model D B) :
    lead m.p 4 (m.paths (fun _ => true)) start := by
  rw [m.open_word _ (fun _ _ _ => rfl)]
  have inner := step (m.lead1 m.generator2) (m.lead1 m.generator3) (by decide) (by decide)
  have middle := step (m.lead1 m.generator1) inner (by decide) (by decide)
  exact step (m.lead1 m.generator0) middle (by decide) (by decide)

theorem base :
    form (ground.model.paths (fun _ => true)) 1 := by
  constructor
  · rw [grade,one_zsmul];exact stem ground.model
  rw [one_pow,mul_one]
  exact on _ (fun _ _ _ => rfl)

theorem other :
    form (ground.model.paths (fun _ => true))⁻¹ (-1) := by
  refine ⟨back base.1,?_⟩
  have h : Brunnian.lit (fun _ => true) Brunnian.four 0 := fun _ _ _ => rfl
  have j : quadratic R (ground.model.mer 0) := polynomial ground.uv _ (ground.model.loop 0)
  have e := symmetric q j
    (word (ground.model.mer 1) (word (ground.model.mer 2) (ground.model.mer 3)))
  have hit := base.2
  rw [show (-48:ℤ)*(-1)^2= -48*1^2 by ring]
  rw [raw,ground.model.open_word _ h,←e,←ground.model.open_word _ h]
  exact hit

theorem identity : form 1 0 := by
  constructor
  · refine ⟨0,by simp,by simp⟩
  rw [raw,Units.val_one,sub_self]
  simpa using zero

theorem natural (a : form x k) (n : ℕ) : form (x^n) ((n:ℤ)*k) := by
  induction n with
  | zero => simpa using identity
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact join ih a

theorem power (k : ℤ) : form ((ground.model.paths (fun _ => true))^k) k := by
  cases k with
  | ofNat n =>
    rw [show Int.ofNat n=(n:ℤ) from rfl,zpow_natCast]
    simpa using natural base n
  | negSucc n =>
    rw [show Int.negSucc n= -((n+1:ℕ):ℤ) from rfl,zpow_neg,zpow_natCast,←inv_pow]
    simpa using natural other (n+1)

end
end KnotRoundTrip.Next.Jones.Laurent.Stack
