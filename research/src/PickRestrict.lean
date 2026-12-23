import PickSpace

/-! The deformation fixes the observed assignment point throughout.
It therefore restricts to every chosen observation fibre, even when
the fibre is defined after the global homotopy has been constructed. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

variable {A : Set Space}
def over (n : ℕ) (s c : Bits) (A : Set Space) : Set Space :=
  {p | p∈badClock n s c ∧ view (0:ℝ) n p∈A}

theorem unchanged (n : ℕ) (m : Chambers.Geo.between p
    (inject 0 n (view (0:ℝ) n p)) q) : view (0:ℝ) n q=view 0 n p := by
  funext i
  by_cases h : i<n+1
  · simp only [view,ite_eq_left h]
    apply m
    rw [inject,ite_eq_left (by omega),view,Nat.add_sub_cancel,ite_eq_left h]
  simp only [view,ite_eq_right h]

def forget (e : shell φ.encode.length s) (h : φ.Is3CNF) (A : Set Space) :
    C(↥(over φ.encode.length s (candidate φ.encode) A),↥(cube φ ∩ A)) :=
  ⟨fun p => ⟨_,from_clock e h p.2.1,p.2.2⟩,
    ((view_c _).comp continuous_subtype_val).subtype_mk _⟩
def retain (e : shell φ.encode.length s) (h : φ.Is3CNF) (A : Set Space) :
    C(↥(cube φ ∩ A),↥(over φ.encode.length s (candidate φ.encode) A)) :=
  ⟨fun p => ⟨_,to_clock e h p.2.1,by rw [back p.2.1];exact p.2.2⟩,
    ((inject_c _).comp continuous_subtype_val).subtype_mk _⟩

def restrict (e : shell φ.encode.length s) (h : φ.Is3CNF) (A : Set Space) :
    ↥(over φ.encode.length s (candidate φ.encode) A) ≃ₕ ↥(cube φ ∩ A) where
  toFun := forget e h A
  invFun := retain e h A
  left_inv := by
    symm
    let T := ↥(over φ.encode.length s (candidate φ.encode) A)
    let f := (retain e h A).comp (forget e h A)
    have v : Continuous (fun x : I×T => (f x.2).val) :=
      continuous_subtype_val.comp (f.continuous.comp continuous_snd)
    refine Flags.sweep (fun x : I×T => Chambers.Geo.line x.2.val (f x.2).val x.1)
      (Flags.line_c (continuous_subtype_val.comp continuous_snd) v continuous_fst)
      ?_ (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
    rintro ⟨t,p⟩
    obtain ⟨u,b⟩ := Chambers.Geo.along p.2.1.1 (f p).2.1.1 t
    refine ⟨shift e h p.2.1 u b,?_⟩
    exact (unchanged _ b).symm ▸ p.2.2
  right_inv := by
    have u : (forget e h A).comp (retain e h A)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      exact fun p => Subtype.ext (back p.2.1)
    rw [u]

def anomaly (Y : Set Space) := Y.Nonempty ∧ ¬ContractibleSpace ↥Y
theorem reflected (e : shell φ.encode.length s) (h : φ.Is3CNF) (A : Set Space) :
    anomaly (over φ.encode.length s (candidate φ.encode) A) ↔ anomaly (cube φ ∩ A) := by
  rw [anomaly,anomaly,(restrict e h A).contractibleSpace_iff]
  apply and_congr_left
  intro _
  exact ⟨fun ⟨p,v⟩ => ⟨_,(forget e h A ⟨p,v⟩).2⟩,fun ⟨p,v⟩ => ⟨_,(retain e h A ⟨p,v⟩).2⟩⟩

end
end KnotRoundTrip.Next.Shore.Pick
