import VLManyDiagonal

/-!
Exact CP rank and exact weighted price, with a precision depending
only on the number of row labels and passive coordinates. Neither
a shared counterexample nor an a priori rank-additivity law is used.
-/
namespace VerifierLift.Many
noncomputable section
open scoped Classical
variable {D I U : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
  {q : ℕ}

def order (D I : Type) [Fintype D] [Fintype I] := Fintype.card (Port D I)
def precision (n q : ℕ) := 4*(3*n)^5≤2^q

omit [DecidableEq I] [DecidableEq D] in
theorem room [Nonempty D] : boost I≤order D I := by
  have p := Fintype.card_pos (α:=D)
  simp only [boost,order,Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

theorem detected (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (V : I → U → Prop) :
    ∃ t : Test (Port D I) (Address I U) (Lattice.Out D I (↥(active V))),
      t.read (panel D V)=1 ∧ t.scale=2 ∧ t.delta≤2*(3*(order D I:ℝ))^4 := by
  let S := active V
  have witness (i : ↥S) : ∃ u, V i.val u := activated.mp i.property
  choose w ok using witness
  obtain ⟨x,y,z⟩ := Pencil.marks (D:=D) (data S)
  obtain ⟨p,eq,cap,amp⟩ := Lattice.detected x y z (Pencil.thin_pin D I)
    (Pencil.thin_twist (small S)) (Lattice.extend (Lattice.twice (D:=D) (dual S)) le_rfl)
  let J := Port D I
  let pull : Tensor J (Address I U) →+ Tensor J Pencil.Tri :=
    Reflect.across.comp (collect S w)
  let test : Test J (Address I U) (Lattice.Out D I (↥S)) := {
    read := p.read.comp pull
    scale := p.scale
    delta := p.delta*(3*boost I)
    cap := fun h => p.cap (Reflect.rank (natural w h))
    grid := fun h => p.grid (Reflect.grid (grid w h))
    tiny := by
      intro e T pos h i j
      rw [mul_assoc,mul_assoc]
      exact p.tiny (by positivity) (Reflect.bound (noise w pos h)) i j }
  refine ⟨test,?_,cap,?_⟩
  · change p.read (Reflect.across (collect S w (panel D V)))=1
    rw [measure w ok,eq]
  · change p.delta*(3*boost I)≤_
    rw [amp,Nat.cast_one,mul_one]
    have le : (boost I:ℝ)≤order D I := Nat.cast_le.mpr room
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le
      (by norm_num : (0:ℝ)≤3)) (by positivity)).trans_eq ?_
    unfold order
    ring

omit [DecidableEq D] [DecidableEq I] in
theorem safe [Nonempty D] {Y : Type} [Fintype Y] [DecidableEq Y]
    {T : Tensor (Port D I) (Address I U)}
    (p : Test (Port D I) (Address I U) Y) (eq : p.read T=1)
    (scale : p.scale=2) (accuracy : p.delta≤2*(3*(order D I:ℝ))^4)
    (limit : Fintype.card Y ≤ 3*order D I) (sufficient : precision (order D I) q)
    (u : Joint T) (hu : u.precise q) :
    q*Fintype.card Y ≤ 2*u.cost q := by
  have big : 0<order D I := lt_of_lt_of_le (by unfold boost;omega) room
  let d : ℝ := 2*(3*(order D I:ℝ))^4*(1/2^q)
  have pos : 0<d := by unfold d;positivity
  have window : (∑ _ : Y,d)≤1/2 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have le : (Fintype.card Y:ℝ) ≤ 3*order D I := by exact_mod_cast limit
    have enough : (4:ℝ)*(3*(order D I:ℝ))^5≤2^q := by
      unfold precision at sufficient
      exact_mod_cast sufficient
    refine (mul_le_mul_of_nonneg_right le pos.le).trans ?_
    unfold d
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact (show _ = (4:ℝ)*(3*(order D I:ℝ))^5 by ring).trans_le enough
  have floor := p.row_lower eq u hu (fun _ => d) (fun _ => pos) window
    (fun i j => (p.tiny (by positivity) hu.2 i j).trans
      (mul_le_mul_of_nonneg_right accuracy (by positivity)))
  rwa [scale] at floor

theorem optimal (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (V : I → U → Prop) :
    IsLeast {r | Width (panel D V) r} (order D I+(active V).card) ∧
    ∀ q, precision (order D I) q →
      IsLeast {r | Pay (panel D V) q r} (q*(order D I+(active V).card)) := by
  obtain ⟨a,u,_,_,pay⟩ := upper D V
  obtain ⟨p,z,c,b⟩ := detected D V
  have small : Fintype.card (↥(active V)) ≤ Fintype.card I := by
    rw [Fintype.card_coe];exact Finset.card_le_univ _
  obtain ⟨n,lim⟩ := Lattice.size (D:=D) small
  rw [Fintype.card_coe] at n
  refine ⟨⟨a,fun r h => ?_⟩,fun q ok => ⟨⟨u,(pay _).1,(pay _).2.2.2⟩,?_⟩⟩
  · have lo := p.cap h
    rw [z,Matrix.rank_one,c,n] at lo
    exact Nat.le_of_mul_le_mul_left lo (by decide)
  · rintro _ ⟨t,a,rfl⟩
    have lo := safe p z c b lim ok t a
    rw [n,mul_left_comm] at lo
    exact Nat.le_of_mul_le_mul_left lo (by decide)

end
end VerifierLift.Many
