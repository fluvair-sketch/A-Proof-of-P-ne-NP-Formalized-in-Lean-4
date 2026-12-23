import CapFront

/-! Sweep the high suffix from right to left without changing
a displayed coordinate. Unused cells past the finite width are
trimmed explicitly, just as in the original cubical semantics. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

open Fold (L)
def tail (z : W) (n : ℕ) := {i | 5+N z ≤ i ∧ n ≤ i ∧ i<L z}
def flood (d : Bool) (z : W) (n : ℕ) := paint (tail z n) (fun _ => true) ∘ pin d z 5

theorem later (z : W) (n i : ℕ) (h : i∈tail z n) : N z ≤ i ∧ i≠3+N z := by
  have := h.1;omega

theorem raising (h : vertex (form d z) a) (e : a (2+N z)=false) (n : ℕ) :
    vertex (form d z) (stamp (tail z n) (fun _ => true) a) := by
  let b : TotalAssignment := fun i => if 5+N z ≤ i ∧ n ≤ i then true else a i
  have v : stamp (tail z n) (fun _ => true) a=Chambers.trim (width (form d z)) b := by
    funext i
    rw [stamp,Chambers.trim,bound]
    by_cases q : i<L z
    · simp only [tail,Set.mem_ofPred_eq,q,and_true,b,ite_true]
    rw [ite_eq_right (fun u => q u.2.2),ite_eq_right q]
    exact h.1 i (by rw [bound];omega)
  have f (i) (k : i<5+N z) : b i=a i := ite_eq_right (fun r => k.not_ge r.1)
  have g (j) (l : j<5) : inside z b j=inside z a j := f _ (by omega : j+N z<5+N z)
  have r : inside z b 2=false := (g 2 (by decide)).trans e
  obtain ⟨p,t,_⟩ := (meaning _ _ _).mp h.2
  have u : CNF.evalTotal (inside z b) (core (challenge z))=true := by
    refine fill_tail t.2.2.2 r (g 3 (by decide)) (max 5 (n-N z)) ?_ ?_
    · intro i l;rw [Fold.later,Fold.later]
      exact ite_eq_right (by omega : ¬(5+N z ≤ i+N z ∧ n ≤ i+N z))
    intro i l;rw [Fold.later]
    exact ite_eq_left (by omega : 5+N z ≤ i+N z ∧ n ≤ i+N z)
  rw [v]
  apply Chambers.full
  refine (meaning _ _ _).mpr ⟨transfer p (fun _ q => f _ (by omega)),?_,
    fun t => (Bool.false_ne_true (r.symm.trans t)).elim⟩
  rw [valid,g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide),g 4 (by decide)]
  exact ⟨t.1,t.2.1,t.2.2.1,u⟩

theorem fluid (h : p∈region d z A) (n : ℕ) : flood d z n p∈region d z A := by
  have t := pin_in (n:=5) h le_rfl
  refine ⟨⟨?_,?_⟩,by rw [flood,Function.comp_apply,retained (later _ _)];exact t.2⟩
  · intro i
    rw [flood,Function.comp_apply,paint];split
    · exact ⟨zero_le_one,le_rfl⟩
    exact t.1.1 i
  intro a c
  obtain ⟨w,f,rfl⟩ := lift_corner (U:=tail z n) (b:=fun _ => true) (p:=pin d z 5 p) c
  have r := (f (2+N z)).1 (front_done _ _ _).2.2.1
  exact raising (t.1.2 w f) r n

theorem start (p : Space) (d : Bool) (z : W) : flood d z (L z) p=pin d z 5 p := by
  funext i;exact ite_eq_right (fun t => t.2.2.not_ge t.2.1)
theorem shown (p : Space) (d : Bool) (z : W) (n : ℕ) :
    display z (flood d z n p)=display z p := by
  rw [flood,Function.comp_apply,retained (later _ _),pin,retained (unseen _ _)]
theorem final (d : Bool) (z : W) (p : Space) (h : 5+N z ≤ i) (l : i<L z) :
    flood d z 0 p i=1 := by
  rw [flood,Function.comp_apply,paint,ite_eq_left (show i∈tail z 0 from ⟨h,Nat.zero_le _,l⟩)]
  rfl
end
end KnotRoundTrip.Next.Overall.Cap
