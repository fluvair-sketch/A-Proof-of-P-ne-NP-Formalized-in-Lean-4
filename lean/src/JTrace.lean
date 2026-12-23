import JLead

/-! No determinant or analytic logarithm is needed: inverse symmetry
of a commutator trace with quadratic first factor is exact. -/
namespace KnotRoundTrip.Next.Jones
variable {R A B : Type} [CommRing R] [Ring A] [Algebra R A] [Ring B]

structure Trace (R A : Type) [CommRing R] [Ring A] [Algebra R A] where
  f : A → R
  add : ∀ x y, f (x+y)=f x+f y
  sub : ∀ x y, f (x-y)=f x-f y
  scale : ∀ (a : R) x, f (a • x)=a*f x
  rotate : ∀ x y, f (x*y)=f (y*x)

def quadratic (R : Type) [CommRing R] [Algebra R A] (x : Aˣ) :=
  ∃ a b : R, (↑x⁻¹:A)=a • (1:A)+b • (x:A)

variable (q : Trace R A) {x y : Aˣ}

theorem invariant (z : Aˣ) (a : A) : q.f (z.val*a*↑z⁻¹)=q.f a := by
  rw [q.rotate,←mul_assoc,Units.inv_mul,one_mul]

theorem symmetric (h : quadratic R x) (y : Aˣ) :
    q.f (word x y : A)=q.f (((word x y)⁻¹:Aˣ):A) := by
  obtain ⟨a,b,e⟩ := h
  have w : (word x y)⁻¹=word y x := by unfold word;group
  rw [w]
  simp only [word,Units.val_mul,e,mul_add,mul_smul_comm,mul_one,
    add_mul,smul_mul_assoc,q.add,q.scale]
  have v : q.f (y.val*x.val*↑y⁻¹)=q.f x.val := invariant q y _
  have p : q.f (x.val*y.val*x.val*↑y⁻¹)=q.f (y.val*x.val*↑y⁻¹*x.val) := by
    rw [q.rotate _ x.val];simp only [mul_assoc]
  rw [v,p,mul_assoc x.val y.val (↑y⁻¹),Units.mul_inv,mul_one]

theorem twice (h : quadratic R x) (y : Aˣ) :
    let z := word x y
    q.f (((z:A)-1)*((z:A)-1)*↑z⁻¹)=2*(q.f (z:A)-q.f 1) := by
  let z := word x y
  have eq : ((z:A)-1)*((z:A)-1)*↑z⁻¹=((z:A)-1)+((↑z⁻¹:A)-1) := by
    have a : (z.val-1)*↑z⁻¹=1-(↑z⁻¹:A) := by rw [sub_mul,Units.mul_inv,one_mul]
    rw [mul_assoc,a,mul_sub,mul_one,a]
    abel
  change q.f (((z:A)-1)*((z:A)-1)*↑z⁻¹)=_
  rw [eq,q.add,q.sub,q.sub,← symmetric q h y,two_mul]

variable {n m : ℕ} {u v : B} {p : Point R A B}

theorem coefficient (a : lead p n x u) (b : lead p m y v) (hn : 0<n) (hm : 0<m)
    (h : quadratic R x) :
    ∃ t : A, 2*(q.f (word x y : A)-q.f 1)=p.t^(2*(n+m))*q.f t ∧
      p.at0 t=lie u v*lie u v := by
  obtain ⟨t,e,v⟩ := higher (step a b hn hm) (by omega) q.f q.scale
  exact ⟨t,(twice q h y).symm.trans e,v⟩

end KnotRoundTrip.Next.Jones
