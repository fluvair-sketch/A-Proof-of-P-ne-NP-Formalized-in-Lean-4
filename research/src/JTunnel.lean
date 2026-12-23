import JLocal

/-! Transport local cup-cap matrices along the actual pure braid
meridians. The normalized local action is I+A⁻² E. Each meridian
has a scalar u=A². These scalars cancel on commutators. -/
namespace KnotRoundTrip.Next.Jones.Five
noncomputable section
namespace Ground
variable {R : Type} [CommRing R] (s : Ground R)

theorem undo (x y : R) (uv : x*y=1) (e : s.A) (tl : e*e=(-(x+y)) • e) :
    (1+y • e)*(1+x • e)=1 := by
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,
    smul_smul,tl,mul_comm y x,uv,one_smul,add_assoc,
    ←add_smul,←add_smul]
  rw [show x+(y+ -(x+y))=0 by ring,zero_smul,add_zero]

def over (j : Site) : s.Aˣ where
  val := 1+s.v • s.E j
  inv := 1+s.u • s.E j
  val_inv := s.undo _ _ s.uv _ (s.squared j)
  inv_val := s.undo _ _ ((mul_comm _ _).trans s.uv) _ (by rw [add_comm,s.squared])

theorem expanded (i : Site) : s.u • ((s.over i).val*(s.over i).val)=turn s.u s.v (s.E i) := by
  let e := s.E i
  have eq : s.u*(s.v+(s.v+s.v*s.v*(-(s.u+s.v))))=1-s.v^2 := by
    calc
      _ = s.u*s.v*(1+(1-s.u*s.v-s.v^2)) := by ring
      _ = _ := by rw [s.uv];ring
  change s.u • ((1+s.v • e)*(1+s.v • e))=_
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,
    smul_smul,show e*e=_ from s.squared i,smul_smul]
  unfold e
  rw [add_assoc,←add_smul,←add_smul,smul_add,smul_smul,eq]
  rfl

theorem special (a : s.A) (c : R) (e : s.ε c=1) : s.point.at0 (c • a)=s.point.at0 a := by
  change evaluate (s.ε.mapMatrix (c • a.val))=evaluate (s.ε.mapMatrix a.val)
  apply congrArg
  ext i j
  change s.ε ((c • a.val) i j)=s.ε (a.val i j)
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,e,one_mul]

theorem positive (i : Site) : s.point.at0 (s.over i).val=wire (swap i) := by
  change s.point.at0 (1+s.v • s.E i)=_
  rw [map_add,map_one,s.special _ _ s.ev,s.specialized]
  abel
theorem negative (i : Site) : s.point.at0 ((s.over i)⁻¹).val=wire (swap i) := by
  change s.point.at0 (1+s.u • s.E i)=_
  rw [map_add,map_one,s.special _ _ s.eu,s.specialized]
  abel

def corridor : Site → s.Aˣ
  | 0 => (s.over 3)⁻¹ * (s.over 2)⁻¹ * (s.over 1)⁻¹
  | 1 => (s.over 3)⁻¹ * (s.over 2)⁻¹
  | 2 => (s.over 3)⁻¹
  | 3 => 1

def transported (i : Site) :=
  (s.corridor i).val * s.E i * ((s.corridor i)⁻¹).val
theorem square (i : Site) :
    s.transported i*s.transported i=(-(s.u+s.v)) • s.transported i := by
  let w := s.corridor i
  have assoc : (w.val*s.E i*↑w⁻¹)*(w.val*s.E i*↑w⁻¹)=
      w.val*(s.E i*s.E i)*↑w⁻¹ := by
    simp only [mul_assoc,Units.inv_mul_cancel_left]
  exact assoc.trans (by rw [s.squared,mul_smul_comm,smul_mul_assoc];rfl)

theorem meridian_word (i : Site) :
    turn s.u s.v (s.transported i)=s.u •
      ((s.corridor i).val*((s.over i).val*(s.over i).val)*((s.corridor i)⁻¹).val) := by
  rw [←smul_mul_assoc,←mul_smul_comm,s.expanded,turn,turn]
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_one,Units.mul_inv]
  rfl

def direct : Site → Op
  | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3
theorem at_one (i : Site) : s.point.at0 (s.transported i)=direct i-1 := by
  have e : s.point.at0 ((s.corridor i).val)*s.point.at0 (((s.corridor i)⁻¹).val)=1 := by
    rw [←map_mul,Units.mul_inv,map_one]
  rw [transported,map_mul,map_mul,s.specialized,mul_sub,sub_mul,mul_one,e]
  apply congrArg (· - 1)
  fin_cases i <;>
    simp only [corridor,Units.val_mul,mul_inv_rev,inv_inv,Units.val_one,inv_one,
      map_mul,map_one,positive,negative,direct,one_mul,mul_one] <;>
    apply AddMonoidHom.ext <;> intro v <;> funext a <;> rfl

def model : Model R s.A where
  u := s.u
  v := s.v
  uv := s.uv
  p := s.point
  parameter := rfl
  cap := fun j => s.transported (Fin.ofNat 4 j)
  loop := fun _ => s.square _
  generator0 := s.at_one 0
  generator1 := s.at_one 1
  generator2 := s.at_one 2
  generator3 := s.at_one 3
  trace := s.close
  spec := s.ε
  compatible := s.compatibility

end Ground
end
end KnotRoundTrip.Next.Jones.Five
