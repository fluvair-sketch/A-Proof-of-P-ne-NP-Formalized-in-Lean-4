import VLLocalTree

/-!
Optimal uniform slack of the local real inequality system. The bound
is independent of the number of false words. The numerator is one,
and the denominator is one plus the shortest conflicting tree size.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open LivePairs (Query view)
open Inventory (domain defect)
variable {k L b n : ℕ} {s : Letter} {u : Query}

def possible (k L b : ℕ) (s : Letter) (n : ℕ) := n=b ∨ Tree k (domain L) s n

theorem nonempty (k L b : ℕ) (s : Letter) : ∃ n, possible k L b s n := ⟨b,Or.inl rfl⟩

def dist (k L b : ℕ) (s : Letter) := Nat.find (nonempty k L b s)

theorem alternative (k L b : ℕ) (s : Letter) :
    dist k L b s=b ∨ Tree k (domain L) s (dist k L b s) :=
  Nat.find_spec (nonempty k L b s)

theorem cap (k L b : ℕ) (s : Letter) : dist k L b s≤b :=
  Nat.find_min' (nonempty k L b s) (Or.inl rfl)

theorem from_tree (b : ℕ) (t : Tree k (domain L) s n) : dist k L b s≤n :=
  Nat.find_min' (nonempty k L b s) (Or.inr t)

theorem metric (k L b : ℕ) (a : u∈domain L) (u0 : usable u) :
    dist k L b (view k u) ≤ 1 + if height u=0 then 0 else
      dist k L b (view k (next u false)) + dist k L b (view k (next u true)) := by
  split
  · next z => exact from_tree b (Tree.leaf _ a z (u0 z))
  · next nz =>
    rcases alternative k L b (view k (next u false)) with e|f
    · have := cap k L b (view k u);omega
    rcases alternative k L b (view k (next u true)) with e|g
    · have := cap k L b (view k u);omega
    rw [← Nat.add_assoc]
    exact from_tree b (Tree.join u a (Nat.pos_of_ne_zero nz) f g)

def potential (k L b : ℕ) (s : Letter) : ℝ := (dist k L b s:ℝ)/b

theorem interval (k L : ℕ) (hb : 0<b) (s : Letter) :
    0≤potential k L b s ∧ potential k L b s≤1 := by
  unfold potential
  exact ⟨by positivity,(div_le_one (by positivity : 0<(b:ℝ))).mpr
    (Nat.cast_le.mpr (cap _ _ _ _))⟩

theorem feasible (hb : 0<b) (ok : ∀ n, Mark k L n → b≤n+1) :
    Fits k L (potential k L b) (1/b) := by
  have br : 0<(b:ℝ) := by exact_mod_cast hb
  constructor
  · intro u a w hit
    have c : b≤dist k L b (view k u)+1 := by
      rcases alternative k L b (view k u) with e|t
      · omega
      · exact ok _ ⟨u,a,w,hit,t⟩
    rw [potential,← add_div,le_div_iff₀ br,one_mul]
    exact_mod_cast c
  · intro u a ok'
    have h := metric k L b a ok'
    unfold demand potential
    by_cases z : height u=0
    · rw [ite_eq_left z,sub_zero,div_le_div_iff_of_pos_right br]
      rw [ite_eq_left z,add_zero] at h
      exact_mod_cast h
    · rw [ite_eq_right z,← add_div,← sub_div,div_le_div_iff_of_pos_right br,sub_le_iff_le_add]
      rw [ite_eq_right z] at h
      exact_mod_cast h

def losses (k L : ℕ) := {e : ℝ | 0≤e ∧ ∃ x, Fits k L x e}

theorem minimum {d : ℕ} (pos : Mark k L d) (opt : ∀ n, Mark k L n → d≤n) :
    IsLeast (losses k L) (1/((d+1:ℕ):ℝ)) := by
  have p : 0<((d+1:ℕ):ℝ) := by positivity
  refine ⟨⟨by positivity,_,feasible (Nat.succ_pos d) (fun n t => Nat.succ_le_succ (opt n t))⟩,?_⟩
  rintro e ⟨_,x,h⟩
  rw [div_le_iff₀ p,mul_comm]
  exact pos.forces h

theorem sharp (k L : ℕ) :
    (defect k L=0 ∧ IsLeast (losses k L) 0) ∨
    (0<defect k L ∧ ∃ d, Mark k L d ∧ (∀ n, Mark k L n → d≤n) ∧
      0<d ∧ d+1≤2^capacity k ∧ IsLeast (losses k L) (1/((d+1:ℕ):ℝ))) := by
  rcases Nat.eq_zero_or_pos (defect k L) with z|g
  · exact Or.inl ⟨z,⟨le_rfl,_,upper z⟩,fun _ h => h.1⟩
  obtain ⟨r,hr,small⟩ := (finite_system k L).2.1.mp g
  have ex : ∃ n, Mark k L n := ⟨_,hr⟩
  let d := Nat.find ex
  have h : Mark k L d := Nat.find_spec ex
  have opt : ∀ n, Mark k L n → d≤n := fun _ t => Nat.find_min' ex t
  refine Or.inr ⟨g,d,h,opt,?_,(Nat.succ_le_succ (opt r hr)).trans small,minimum h opt⟩
  obtain ⟨_,_,_,_,t⟩ := h
  exact t.positive

theorem forced (g : 0<defect k L) {x : Letter → ℝ} {e : ℝ} (h : Fits k L x e) :
    1 ≤ (2:ℝ)^capacity k * e := by
  obtain ⟨n,m,b⟩ := (finite_system k L).2.1.mp g
  have a := m.forces h
  have pos : 0≤e := nonneg_of_mul_nonneg_right (zero_le_one.trans a) (by positivity)
  exact a.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b) pos)

end
end VerifierLift.Local
