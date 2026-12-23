import VLBoxGap

/-! Align the two active groups with the exact original Replay size
2^(3*s). No zero-padding of the two matrix ports is needed. Only the
Boolean corner is padded; all unused bits are ignored. -/
namespace VerifierLift.Aligned
noncomputable section
open scoped Classical
open PNP Replay
open VerifierLift.Lattice (Cube Small Big)
variable {a t : ℕ}

def dim (a : ℕ) := 3*a+1
def depth (t a : ℕ) := Nat.size (t*dim a)/3
def width (t a : ℕ) := 3*depth t a+2
def k (t a : ℕ) := 2^(width t a)-1
def scale (t a : ℕ) := dim a*depth t a + 2*a+1
def E (t a : ℕ) := 3*scale t a
def N (t a : ℕ) := 2^E t a
def gain (t a : ℕ) := (k t a)^dim a
abbrev Row (t a : ℕ) := Small (dim a) (k t a)
abbrev Axis (t a : ℕ) := Big (dim a) (k t a)
abbrev Ports (t a : ℕ) := Port (Fin 0) (Axis t a)

theorem successor (t a : ℕ) : k t a+1=(2:ℕ)^(width t a) :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

theorem radix (t a : ℕ) :
    t*dim a < k t a+1 ∧ 1 ≤ k t a ∧ 1≤scale t a := by
  have g : t*dim a < 2^(width t a) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
      (show Nat.size (t*dim a) ≤ width t a by unfold width depth;omega))
  have m : 2^2 ≤ (2:ℕ)^(width t a) :=
    Nat.pow_le_pow_right (by decide) (by unfold width;omega)
  rw [successor]
  unfold k scale
  omega

theorem polynomial (ht : 1≤t) (a : ℕ) :
    k t a+1 ≤ 8*(t*dim a) := by
  have pos : 0<t*dim a := by unfold dim;positivity
  let v := Nat.size (t*dim a)
  have d : 0<v := Nat.size_pos.mpr pos
  have bound : 2^(v-1) ≤ t*dim a := Nat.lt_size.mp (show v-1<v by omega)
  have upper : 2^v ≤ 2*(t*dim a) := by
    calc
      _ = 2^(v-1+1) := by rw [Nat.sub_add_cancel d]
      _ ≤ _ := by rw [pow_succ'];exact Nat.mul_le_mul_left 2 bound
  rw [successor]
  calc
    _ ≤ 2^(v+2) := Nat.pow_le_pow_right (by decide) (by unfold width depth v;omega)
    _ ≤ 2*(t*dim a)*2^2 := by rw [pow_add];exact Nat.mul_le_mul_right _ upper
    _ = _ := by ring

theorem length_eq (t a : ℕ) : E t a = 1+width t a*dim a := by
  unfold E width scale dim
  ring

theorem size (t a : ℕ) : N t a=2*(k t a+1)^dim a := by
  rw [N,length_eq,pow_add,pow_one,successor,pow_mul]

theorem card (t a : ℕ) : Fintype.card (Ports t a)=N t a := by
  simp only [Ports,Port,Axis,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Lattice.card_big,size]
  ring

def order (t a : ℕ) : Slot (E t a) ≃ Ports t a :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (card t a).symm)

theorem proportion (t a : ℕ) :
    (t-1)*N t a ≤ 2*t*gain t a ∧ 2*gain t a ≤ N t a := by
  have p := (radix t a).1
  have step := Lattice.shells (3*a) (k t a)
  change (k t a+1)^dim a ≤ gain t a + dim a*(k t a+1)^(3*a) at step
  have b : t*(dim a*(k t a+1)^(3*a)) ≤ (k t a+1)^dim a := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ p.le).trans_eq (pow_succ' _ _).symm
  have w := Nat.mul_le_mul_left t step
  rw [mul_add] at w
  rw [size]
  constructor
  · rw [Nat.sub_mul,one_mul]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith only [b,w]
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ _) _)

def small (a : ℕ) : Fin a ↪ Fin (dim a) := Fin.castLEEmb (by unfold dim;omega)

def pad (V : Cube a → Prop) (u : Cube (dim a)) := V (u ∘ small a)

theorem preserved (V : Cube a → Prop) : (∃ u, pad V u) ↔ ∃ w,V w := by
  constructor
  · exact fun ⟨u,h⟩ => ⟨_,h⟩
  · rintro ⟨w,h⟩
    let u : Cube (dim a) := Function.extend (small a) w (fun _ => false)
    have e : u ∘ small a=w := funext (fun i =>
      (small a).injective.extend_apply w (fun _ => false) i)
    exact ⟨u,by rw [pad,e];exact h⟩

def excess (t : ℕ) (V : Cube a → Prop) := if ∃ w, V w then gain t a else 0

theorem used (t : ℕ) (V : Cube a → Prop) :
    Lattice.used (pad V) (Finset.univ : Finset (Row t a))=excess t V := by
  simp only [Lattice.used,preserved,Lattice.full_card,excess,gain]

end
end VerifierLift.Aligned
