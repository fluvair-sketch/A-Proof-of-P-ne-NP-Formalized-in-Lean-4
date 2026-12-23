import FiberOracle

/-! Sharp query/list tradeoff on the paired graph. Only the n-bit
location is requested; naming the side of the hole is not required. -/
namespace FiberOracle
open BarrierRoundTrip
open ProjectedDensity (Witness)
open ExtensionBound (vertex)
open MvPolynomial
open scoped Classical
noncomputable section

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)] {n : ℕ}

def scan (i : ι) (rest : List (Witness n)) : List (Witness n) → Search K n
  | [] => .out rest
  | a::as => .ask i (vertex (Paired.point (false,other a) (false,other a,a)))
    (fun v => if v=1 then .out [a] else scan i rest as)

theorem scan_ok (i : ι) (hn : 0<n) (b : Bool) (z : Witness n) (P : Input K n)
    (valid : Paired.valid b z (P i)) (rest xs : List (Witness n)) (hit : z ∈ xs ++ rest) :
    z ∈ run P (scan i rest xs) := by
  induction xs with
  | nil => exact hit
  | cons a xs ih =>
    rw [scan,run,valid.2]
    by_cases e : a=z
    · subst a
      simp [probe hn,run]
    · have mem : z ∈ xs ++ rest := (List.mem_cons.mp hit).resolve_left (Ne.symm e)
      simp [probe hn,e];exact ih mem

theorem limits (i : ι) (P : Input K n) (rest xs : List (Witness n)) :
    spent P (scan i rest xs) ≤ xs.length ∧
    (run P (scan i rest xs)).length ≤ max 1 rest.length := by
  induction xs with
  | nil => exact ⟨le_rfl,le_max_right _ _⟩
  | cons a xs ih =>
    rw [scan,run,spent,List.length_cons]
    split
    · exact ⟨Nat.succ_le_succ (Nat.zero_le _),le_max_left _ _⟩
    · exact ⟨Nat.succ_le_succ ih.1,ih.2⟩

def within (R : Search K n) (q s : ℕ) :=
  ∀ b z (P : Input K n), (∀ j, Paired.valid b z (P j)) →
    spent P R ≤ q ∧ (run P R).length ≤ s

theorem exact [∀ i, Fintype (K i)] (i : ι) (hn : 0<n) (q s : ℕ) (pos : 0<s) :
    (∃ R : Search K n, covers R ∧ within R q s) ↔ 2^n ≤ q+s := by
  constructor
  · rintro ⟨R,ok,small⟩
    obtain ⟨b,z,P,h,hard⟩ := lower i R ok
    obtain ⟨le,lt⟩ := small _ _ P h
    exact hard.trans (Nat.add_le_add le lt)
  · intro le
    let xs := (Finset.univ : Finset (Witness n)).toList
    have size : xs.length = 2^n := by simp [xs,Witness]
    refine ⟨scan i (xs.drop q) (xs.take q),?_,?_⟩
    · intro b z P h
      apply scan_ok i hn b z P (h i)
      rw [List.take_append_drop];simp [xs]
    · intro b z P _
      obtain ⟨t,r⟩ := limits i P (xs.drop q) (xs.take q)
      rw [List.length_drop,size] at r
      exact ⟨t.trans (List.length_take_le _ _),r.trans (by omega)⟩

theorem one [∀ i, Fintype (K i)] (i : ι) (hn : 0<n) (q : ℕ) :
    (∃ R : Search K n, covers R ∧ within R q 1) ↔ 2^n - 1 ≤ q := by
  rw [exact i hn q 1 (by decide)]
  omega
end
end FiberOracle

#print axioms FiberOracle.exact
#print axioms FiberOracle.one
