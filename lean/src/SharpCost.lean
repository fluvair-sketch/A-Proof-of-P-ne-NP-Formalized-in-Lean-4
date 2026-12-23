import ClauseCube

/-!
A bona fide linear cube of dimension m^3 inside the length-1024m^4
promise. This is a matching lower bound in the free-affine, paid-product
model. No transfer from a bit machine is postulated.
-/
namespace VerifierLift.Registers
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Tables
variable {L m k : ℕ}

def Good (m : ℕ) (w : Word) :=
  w.length ≤ (encoded (0:Bits m)).length+1 ∧ CNF.eval w (base m) = true

def location {w : Word} (h : Good m w) : Addr m :=
  (exists_address h.2).choose

theorem at_position {w : Word} (h : Good m w) : occupies w (location h) :=
  (exists_address h.2).choose_spec

theorem marked_iff (v : Bits m) {w : Word} (h : Good m w) :
    ThreeSAT.Witness (encoded v) w ↔ v (location h) ≠ 0 := by
  constructor
  · rintro ⟨⟨φ,eq,_,sat⟩,_⟩
    have e : form v = φ := CNF.encode_injective eq
    subst φ
    exact ((form_iff _ _).mp sat).2 _ (at_position h)
  · intro nz
    have eval : CNF.eval w (form v) = true := (form_iff _ _).mpr ⟨h.2,fun a ha =>
      (single h.2 (at_position h) ha) ▸ nz⟩
    have len : w.length ≤ (encoded v).length+1 := by rw [same_length];exact h.1
    exact ⟨⟨form v,rfl,len,eval⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (form_ok v)⟩

theorem must_good (v : Bits m) {w : Word} (e : ThreeSAT.Witness (encoded v) w) : Good m w := by
  obtain ⟨⟨φ,eq,len,sat⟩,_⟩ := e
  have h : form v = φ := CNF.encode_injective eq
  subst φ
  exact ⟨by rw [← same_length v];exact len,((form_iff w v).mp sat).1⟩

def embed (m L : ℕ) : Bits m →ₗ[Parity.F] Table L where
  toFun v w := if h : Good m w.val then v (location h) else 0
  map_add' := by
    intro a b
    funext w
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro c a
    funext w
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem table (v : Bits m) (L : ℕ) : embed m L v = tab L (encoded v) := by
  funext w
  change (if h : Good m w.val then v (location h) else 0) = _
  by_cases h : Good m w.val
  · rw [dif_pos h,tab]
    by_cases zero : v (location h) = 0
    · rw [ite_eq_right (mt (marked_iff v h).mp (not_not.mpr zero)),zero]
    · rw [ite_eq_left ((marked_iff v h).mpr zero)]
      have bit : ∀ z : Parity.F, z = 0 ∨ z = 1 := by decide
      exact (bit _).resolve_left zero
  · rw [dif_neg h,tab,ite_eq_right (mt (must_good v) h)]

theorem independent_cube (hm : 0 < m) (space : 1024*m^4 ≤ L) :
    Function.Injective (embed m L) ∧ Set.range (embed m L) ⊆ promise L := by
  constructor
  · intro v u eq
    funext a
    have good : Good m (exampleWord a) := ⟨(fits _ a).trans (Nat.le_succ _),(works a).1⟩
    have hl := (fits (0 : Bits m) a).trans ((lengths hm _).trans space)
    let i : Index L := ⟨exampleWord a,mem_keySet.mpr ⟨hl.trans (Nat.le_succ _),trivial⟩⟩
    have at_a : location good = a := single good.2 (at_position good) (works a).2
    have h := congrFun eq i
    change (if g : Good m (exampleWord a) then v (location g) else 0) =
        if g : Good m (exampleWord a) then u (location g) else 0 at h
    rw [dif_pos good,dif_pos good,at_a] at h
    exact h
  · rintro _ ⟨v,rfl⟩
    exact ⟨encoded v,(lengths hm v).trans space,table v L⟩

theorem lower (hm : 0 < m) (space : 1024*m^4 ≤ L) (solve : Parity.Solves (promise L) k) :
    m^3 ≤ k+1 := by
  obtain ⟨inj,inside⟩ := independent_cube hm space
  obtain ⟨S,len,good⟩ := (Parity.characterization _ _).mp solve
  let R := S.map fun l => l.comp (embed m L)
  have all : Parity.Detects Set.univ R := by
    intro v _ zero
    apply inj
    rw [map_zero]
    exact good _ (inside ⟨v,rfl⟩) fun l hl => zero _ (List.mem_map.mpr ⟨l,hl,rfl⟩)
  have bound := Parity.independent R all
  rw [addr_count,List.length_map] at bound
  exact bound.trans len

/-- An explicit cofinal scale with no asymptotic constants hidden.
6^4≥1024 and 8·6^3=1728. Both bounds refer to the same promise. -/
theorem matched (hm : 0 < m) :
    Parity.Solves (promise (1024*m^4)) (1728*m^3) ∧
    ∀ k, Parity.Solves (promise (1024*m^4)) k → m^3 ≤ k+1 := by
  refine ⟨?_,fun _ h => lower hm le_rfl h⟩
  have budget : 1024*m^4 ≤ (6*m)^4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have up := upper (by omega : 0 < 6*m) budget
  rw [show 8*(6*m)^3 = 1728*m^3 by ring] at up
  exact up

end
end VerifierLift.Registers
