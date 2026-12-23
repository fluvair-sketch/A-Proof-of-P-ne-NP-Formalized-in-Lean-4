import StackExtension
import UniformStack
import RelativeMachines

/-! One stack predicate connects explicit descriptions, independent
truth tables, and a single family of oracle slices. The representation
is part of the model. Conversion in the reverse direction is not free. -/
namespace BarrierRoundTrip.Stack
open ProjectedDensity UniformStack Complexity
open Weave.OddCube (Corner Filling)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

variable {m n : ℕ}
abbrev Samples (n : ℕ) := Corner → Corner → Witness n

def probed (T : Table n) (c : Samples n) : LocalNatural.Block :=
  fun i j => T i j (c i j)

/-- The bounded move is an m-bit address and 64 n-bit words. A
universal challenge is just one n-bit word. All tests address one table. -/
theorem two_blocks (f : Filling) (T : Tables m n) : accepts f T ↔
    ∃ a : Witness m, ∃ c : Samples n, ∀ v : Witness n,
      LocalNatural.total f (probed (T a) c) = 1 ∧
      ∀ i j, T a i j v = true → probed (T a) c i j = true := by
  constructor
  · rintro ⟨a,ok⟩
    have one (i j : Corner) : ∃ w, T a i j w = project (T a) i j := by
      by_cases h : ∃ w, T a i j w = true
      · obtain ⟨w,hw⟩ := h
        exact ⟨w,hw.trans (decide_eq_true ⟨w,hw⟩).symm⟩
      · exact ⟨fun _ => false,(Bool.eq_false_of_not_eq_true
          (fun t => h ⟨_,t⟩)).trans (decide_eq_false h).symm⟩
    choose c reads using one
    have eq : probed (T a) c = project (T a) := funext fun i => funext (reads i)
    exact ⟨a,c,fun v => by rw [eq];exact ⟨ok,fun _ _ yes => decide_eq_true ⟨v,yes⟩⟩⟩
  · rintro ⟨a,c,all⟩
    have eq : probed (T a) c = project (T a) := by
      funext i j
      apply Bool.eq_iff_iff.mpr
      rw [project,decide_eq_true_eq]
      exact ⟨fun h => ⟨c i j,h⟩,fun ⟨v,h⟩ => (all v).2 i j h⟩
    exact ⟨a,by rw [← eq];exact (all (fun _ => false)).1⟩

/-- Represent every word of length at most n by an (n+1)-bit address.
Zeros before the initial 1 are ignored. The all-zero address is harmless. -/
def decode {n : ℕ} (b : Witness (n+1)) : W :=
  ((List.ofFn b).dropWhile (fun i => !i)).tail

theorem len (b : Witness (n+1)) : (decode b).length ≤ n := by
  have le : ((List.ofFn b).dropWhile (fun i => !i)).length ≤ (List.ofFn b).length :=
    (List.dropWhile_sublist _).length_le
  rw [List.length_ofFn] at le
  rw [decode,List.length_tail];omega

theorem covers (w : W) (h : w.length ≤ n) : ∃ b : Witness (n+1), decode b = w := by
  have existsFn (k : ℕ) (xs : W) (eq : xs.length=k) :
      ∃ b : Witness k, List.ofFn b=xs := by
    subst k
    exact ⟨xs.get,List.ofFn_get _⟩
  obtain ⟨b,hb⟩ := existsFn (n+1) (List.replicate (n-w.length) false ++ true::w)
    (by simp;omega)
  have go (j : ℕ) :
      ((List.replicate j false ++ true::w).dropWhile (fun i => !i)).tail = w := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ];exact ih
  exact ⟨b,by rw [decode,hb,go]⟩

def width (p q : Polynomial ℕ) (x : W) := q.eval (2*x.length+2+p.eval x.length)

def explicit (p q : Polynomial ℕ) (V : Rules) (x : W) :
    Tables (p.eval x.length+1) (width p q x+1) :=
  fun a i j w => decide (bit q V (pair x (decode a)) i j (decode w))

theorem explicit_iff (p q : Polynomial ℕ) (V : Rules) (f : Filling) (x : W) :
    accepts f (explicit p q V x) ↔ x ∈ lang f p q V := by
  have rows (a : Witness (p.eval x.length+1)) :
      project (explicit p q V x a) = cells q V (pair x (decode a)) := by
    have mono : q.eval (pair x (decode a)).length ≤ width p q x :=
      polynomial_eval_mono_nat q (by rw [pair_length];have := len a;omega)
    funext i j
    rw [project,cells]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨w,hit⟩
      rw [explicit,decide_eq_true_eq] at hit
      exact ⟨_,hit⟩
    · rintro ⟨v,bound,ok⟩
      obtain ⟨w,eq⟩ := covers v (bound.trans mono)
      exact ⟨w,by rw [explicit,decide_eq_true_eq,eq];exact ⟨bound,ok⟩⟩
  constructor
  · rintro ⟨a,h⟩
    rw [rows] at h
    exact ⟨_,len a,h⟩
  · rintro ⟨u,hu,h⟩
    obtain ⟨a,ha⟩ := covers u hu
    exact ⟨a,by rw [rows,ha];exact h⟩

theorem class_iff {f : Filling} (hf : Weave.OddCube.Odd f) (L : Language) :
    L ∈ SigmaP 2 ↔ ∃ p q V, publicRules V ∧ ∀ x, x ∈ L ↔ accepts f (explicit p q V x) := by
  rw [characterization hf]
  constructor
  · rintro ⟨p,q,V,v,rfl⟩
    exact ⟨p,q,V,v,fun x => (explicit_iff _ _ _ _ _).symm⟩
  · rintro ⟨p,q,V,v,h⟩
    exact ⟨p,q,V,v,Set.ext fun x => (h x).trans (explicit_iff _ _ _ _ _)⟩

/-- Reading a length-(m+n) hidden slice as a stack: the outer m bits
are exposed as an address, not supplied as advice. -/
def split (T : Table (m+n)) : Tables m n :=
  fun a i j w => T i j (Fin.append a w)

theorem hidden_iff {f : Filling} (hf : Weave.OddCube.Odd f)
    (b : Bool) (z : Witness (m+n)) :
    accepts f (split (m:=m) (n:=n) (HiddenPanel.panel b z)) ↔ b = true := by
  let a : Witness m := fun i => z (Fin.castAdd n i)
  let w : Witness n := fun j => z (Fin.natAdd m j)
  have pair (x : Witness m) (y : Witness n) :
      Fin.append x y = z ↔ x=a ∧ y=w := by
    constructor
    · intro eq
      exact ⟨funext fun i => by simpa [a] using congrFun eq (Fin.castAdd n i),
        funext fun j => by simpa [w] using congrFun eq (Fin.natAdd m j)⟩
    · rintro ⟨rfl,rfl⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [a]
      · simp [w]
  have genuine : split (HiddenPanel.panel b z) a = HiddenPanel.panel b w := by
    funext i j t
    simp [split,HiddenPanel.panel,pair]
  constructor
  · rintro ⟨x,good⟩
    by_cases eq : x=a
    · rw [eq,genuine] at good
      exact (HiddenPanel.outcome hf _ _).mp good
    · have zero : project (split (n:=n) (HiddenPanel.panel b z) x) = fun _ _ => false := by
        funext i j
        simp [project,split,HiddenPanel.panel,pair,eq]
      rw [zero] at good
      exact (Bool.false_ne_true ((LocalNatural.accept_iff hf _).mp good (false,false,false))).elim
  · intro yes
    exact ⟨a,by rw [genuine]; exact (HiddenPanel.outcome hf _ _).mpr yes⟩

end
end BarrierRoundTrip.Stack

#print axioms BarrierRoundTrip.Stack.two_blocks
#print axioms BarrierRoundTrip.Stack.class_iff
#print axioms BarrierRoundTrip.Stack.hidden_iff
