import Weave.Verified

/-!
Expose the actual sixteen odd rows rather than accepting an unattached
three-bit summary.  The shared kernel filling is the row at the origin.
The exact range persists for *each prescribed odd origin row*.
-/
namespace Weave.Anchored
open Weave.SharedFaces (V all8 vxor sum4 perm_all8_of_mem zero)
open Weave.OddCube (Filling Odd origin)
open Weave.AffineWall
open Weave.Verified (Contract Valid)

abbrev Rows := Input → Filling

def base : Input := (p00,p00)

def readRow (f : Filling) : V :=
  (Bool.xor (f origin) (f (false,false,true)),
   Bool.xor (f origin) (f (false,true,false)),
   Bool.xor (f origin) (f (false,true,true)))

def report (a : Rows) : Transform := fun x => readRow (a x)

def Accepts (a : Rows) : Prop :=
  (∀ x, Odd (a x)) ∧ Contract (report a) (a base)

/-- Encode a prescribed relative triple with an odd parity check bit. -/
def extend (v : V) : Filling
  | (false,false,false) => false
  | (false,false,true) => v.1
  | (false,true,false) => v.2.1
  | (false,true,true) => v.2.2
  | (true,true,true) => !(Bool.xor v.1 (Bool.xor v.2.1 v.2.2))
  | _ => false

theorem extend_correct (v : V) : Odd (extend v) ∧ readRow (extend v) = v := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl⟩

private theorem cancel (u v : V) : vxor u (vxor u v) = v := by
  have h (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by cases a <;> cases b <;> rfl
  exact Prod.ext (h u.1 v.1) (Prod.ext (h u.2.1 v.2.1) (h u.2.2 v.2.2))

private theorem comm (u v : V) : vxor u v = vxor v u :=
  Prod.ext (Bool.xor_comm _ _) (Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _))

def shift (u : V) (t : Transform) : Transform := fun x => vxor u (t x)

private theorem translate4 (u a b c d : V) :
    sum4 (vxor u a) (vxor u b) (vxor u c) (vxor u d) = sum4 a b c d := by
  have h (s i j k l : Bool) :
      ((s ^^ i) ^^ ((s ^^ j) ^^ ((s ^^ k) ^^ (s ^^ l)))) = (i ^^ (j ^^ (k ^^ l))) := by
    cases s <;> cases i <;> cases j <;> cases k <;> cases l <;> rfl
  exact Prod.ext (h _ _ _ _ _) (Prod.ext (h _ _ _ _ _) (h _ _ _ _ _))

theorem shift_outputs (u : V) (t : Transform) : (S (shift u t),R (shift u t)) = (S t,R t) := by
  unfold S R shift
  rw [translate4, translate4]

private theorem passes_shift {t : Transform} {w : Bits} (h : Passes t w) (u : V) :
    Passes (shift u t) w := by
  change ((cube t w).map (vxor u)).Perm all8
  apply perm_all8_of_mem (by rw [List.length_map]; rfl)
  intro v
  have hv : vxor u v ∈ all8 := by
    generalize vxor u v = y
    rcases y with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  exact List.mem_map.mpr ⟨vxor u v, (List.Perm.mem_iff h).mpr hv, cancel u v⟩

theorem shift_three {t : Transform} (h : Three t) (u : V) : Three (shift u t) :=
  ⟨passes_shift h.1 u, passes_shift h.2.1 u, passes_shift h.2.2 u⟩

def withBase (f : Filling) (t : Transform) : Rows :=
  fun x => if x = base then f else extend (t x)

theorem exact_lift {f : Filling} (hf : Odd f) (t : Transform) (ht : t base = readRow f) :
    withBase f t base = f ∧ (∀ x, Odd (withBase f t x)) ∧ report (withBase f t) = t := by
  have hb : withBase f t base = f := by simp [withBase]
  refine ⟨hb,?_,?_⟩
  · intro x
    by_cases h : x = base
    · rw [h,hb]; exact hf
    · rw [withBase, if_neg h]; exact (extend_correct _).1
  · funext x
    unfold report
    by_cases h : x = base
    · rw [h,hb,ht]
    · rw [withBase, if_neg h]; exact (extend_correct _).2

/-- Every nonzero output can be realized without changing the prescribed filling. -/
theorem anchored_spectrum {f : Filling} (hf : Odd f) (s r : V) :
    (∃ a : Rows, a base = f ∧ Accepts a ∧ (S (report a), R (report a)) = (s,r)) ↔
      (s,r) ≠ (zero,zero) := by
  constructor
  · rintro ⟨a,_,ha,out⟩
    rw [← out]
    exact Verified.detects (ha.1 base) ha.2
  · intro h
    obtain ⟨t, out, good⟩ := (Verified.full_spectrum s r).mpr h
    let u := vxor (t base) (readRow f)
    have hu : shift u t base = readRow f := by
      unfold shift u
      rw [comm _ (t base), cancel]
    obtain ⟨hb,odd,eq⟩ := exact_lift hf (shift u t) hu
    refine ⟨withBase f (shift u t),hb,⟨odd,?_⟩,?_⟩
    · rw [eq,hb]
      exact (Verified.contract_iff hf _).mpr
        (shift_three ((Verified.contract_iff hf t).mp (good f hf)) u)
    · rw [eq,shift_outputs,out]

end Weave.Anchored
