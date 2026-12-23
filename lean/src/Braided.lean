import WorkingWheel
import WalshStep

/-!
# A genuine two-choice rotor with no global selector on its allowed edges

At modulus m, one step inserts either m or 2m zeroes at the front and
triples the payload. The tested next variable remains the same logical bit.
The new modulus is 3m and its reduction recovers the old name exactly.
-/
namespace Braided
open LivePairs LiveFork FixedTests PNP Dilation DescentLaw Overlap GearArithmetic
open PNP.PrefixLanguage (Word)
open scoped Classical

def space (m : ℕ) : Set Query := {q | ∃ s p : Word, m ∣ s.length ∧
  p.length < s.length ∧ p <+: s ∧ q = (ForcedWord.board s,p)}

def setBit (s : Word) (m t : ℕ) :=
  List.replicate (m*t) false ++ s ++ s ++ s ++ List.replicate (m*(3-t)) false

def move (m t : ℕ) (q : Query) : Query :=
  (ForcedWord.board (setBit (unboard q.1) m t), List.replicate (m*t) false ++ q.2)

def options (m : ℕ) (q : Query) := {y | ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 ∧ y = move m t q}

def name (m : ℕ) (q : Query) := centered m (NativeClock.dial m 1 (packed q))

theorem native (m k : ℕ) (hm : 0 < m) (high : 2*m ≤ k) :
    ∃ D : List ℕ → ℕ, ∀ q, D (view k q) = name m q := by
  obtain ⟨d,read⟩ := NativeClock.read hm (show 0<1 by decide) high (by omega)
  exact ⟨fun a => centered m (d a),fun q => congrArg (centered m) (read (packed q))⟩

theorem report {m : ℕ} {q : Query} (hm : 0 < m) (h : q ∈ space m) :
    name m q = q.2.length % m := by
  obtain ⟨s,p,div,_,_,rfl⟩ := h
  unfold name NativeClock.dial PNP.TriangleSimulation.radius
  rw [Nat.pow_one,centered_mod _ _ hm]
  exact (congrArg (centered m) (clock s p)).trans (reduce _ _ _ hm div)

theorem valid {m t : ℕ} {q : Query} (h : q ∈ space m) (ht : t ≤ 2) :
    move m t q ∈ space (3*m) ∧ ∀ b, Forced q b → Forced (move m t q) b := by
  obtain ⟨s,p,div,len,pre,rfl⟩ := h
  unfold move
  simp only [unboard_board]
  have next : p ++ [s[p.length]] <+: s := by
    have eq := List.prefix_iff_eq_take.mp pre
    conv => lhs; lhs; rw [eq]
    rw [← List.take_succ_eq_append_getElem len]
    exact List.take_prefix _ _
  have new : (List.replicate (m*t) false ++ p) ++ [s[p.length]] <+: setBit s m t := by
    obtain ⟨v,hv⟩ := next
    refine ⟨v ++ s ++ s ++ List.replicate (m*(3-t)) false,?_⟩
    have eq : v ++ (s ++ (s ++ List.replicate (m*(3-t)) false)) =
        v ++ s ++ s ++ List.replicate (m*(3-t)) false := by simp only [List.append_assoc]
    unfold setBit
    simp only [List.append_assoc]
    rw [← List.append_assoc [s[p.length]] v,← List.append_assoc p ([s[p.length]] ++ v),
      ← List.append_assoc p [s[p.length]] v,hv]
  constructor
  · refine ⟨setBit s m t,List.replicate (m*t) false ++ p,?_,?_,?_,rfl⟩
    · obtain ⟨d,h⟩ := div
      refine ⟨d+1,?_⟩
      simp only [setBit,List.length_append,List.length_replicate,h]
      have e := congrArg (m * ·) (show t + (3-t) = 3 by omega)
      rw [Nat.mul_add] at e
      rw [show m*t + m*d + m*d + m*d + m*(3-t) = m*t + m*(3-t) + 3*(m*d) by ring,e]
      ring
    · have e := new.length_le
      rw [List.length_append] at e
      exact e
    · exact (List.prefix_append _ _).trans new
  · intro b old
    have eq := ((ForcedWord.force s p s[p.length] next).2 b).mp ((old.2 b).mpr rfl)
    rw [eq]
    exact ForcedWord.force _ _ _ new

theorem phase {m t : ℕ} {q : Query} (hm : 0 < m) (h : q ∈ space m) (ht : t ≤ 2) :
    name (3*m) (move m t q) = (m*t + q.2.length) % (3*m) := by
  rw [report (by omega) (valid h ht).1]
  simp only [move,List.length_append,List.length_replicate]

theorem retains {m : ℕ} {q y : Query} (hm : 0 < m) (h : q ∈ space m) (ok : y ∈ options m q) :
    name (3*m) y % m = name m q := by
  obtain ⟨t,_,ht,rfl⟩ := ok
  rw [phase hm h ht,report hm h,Nat.mod_mod_of_dvd _ (dvd_mul_left m 3),Nat.mul_add_mod_self_left]

private theorem digits (u v : ℕ) : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 2 ∧ 1 ≤ b ∧ b ≤ 2 ∧
    (a+u)%3 = (b+v)%3 := by
  by_cases h : (1+u)%3 = (1+v)%3
  · exact ⟨1,1,le_rfl,by decide,le_rfl,by decide,h⟩
  by_cases h' : (1+u)%3 = (2+v)%3
  · exact ⟨1,2,le_rfl,by decide,by decide,le_rfl,h'⟩
  exact ⟨2,1,by decide,le_rfl,le_rfl,by decide,by omega⟩

private theorem match_lengths {m p q a b : ℕ}
    (eq : p % m = q % m) (d : (a+p/m)%3 = (b+q/m)%3) :
    (m*a+p)%(3*m) = (m*b+q)%(3*m) := by
  have form (a n : ℕ) : (m*a+n)%(3*m) = (m*((a+n/m)%3)+n%m)%(3*m) := by
    have h : m*a+n = m*((a+n/m)%3)+n%m + (3*m)*((a+n/m)/3) := by
      have e := congrArg (m*·) (Nat.mod_add_div (a+n/m) 3)
      rw [Nat.mul_add, Nat.mul_add m a] at e
      have en := Nat.mod_add_div n m
      rw [show 3*m*((a+n/m)/3) = m*(3*((a+n/m)/3)) by ring]
      omega
    rw [h,Nat.add_mul_mod_self_left]
  rw [form a p,form b q,eq,d]

theorem turn (m : ℕ) (hm : 0 < m) : Turn (space m) (space (3*m)) (name m)
    (name (3*m)) (options m) := by
  constructor
  · rintro x hx _ ⟨a,_,ha,rfl⟩
    exact (valid hx ha).1
  · rintro x hx _ ⟨a,_,ha,rfl⟩
    exact (valid hx ha).2
  · apply (exchange _ _ _).mp
    intro x hx y hy e
    rw [report hm hx,report hm hy] at e
    obtain ⟨a,b,la,ha,lb,hb,d⟩ := digits (x.2.length/m) (y.2.length/m)
    refine ⟨_,⟨move m a x,⟨a,la,ha,rfl⟩,rfl⟩,move m b y,⟨b,lb,hb,rfl⟩,?_⟩
    rw [phase hm hx ha,phase hm hy hb]
    exact (match_lengths e d).symm
end Braided
