import NLabels
import AColour

/-! This lower bound uses other, strictly smaller, valid canonical
candidates. In particular the bound survives the public elimination
of candidates below the known positive start. All corners work. -/
namespace KnotRoundTrip.Next.Fan
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Plain (price sound)
open Thread (Built)
open Register (Gate)
open Ambiguity (excess trim)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] {t : ℕ} {g : W → W} {d : Gate}
abbrev label (v : Row t) := code (flatten v)
abbrev input (v : Row t) (p : Plan t) := panel (make v p)
abbrev old (v : Row t) (p : Plan t) := source (make v p)
theorem key : Function.Injective (@label t) := code_inj.comp injection

/-- A set test may depend on the entire gate. It need only cover this
one actual top on this row, and it need only force these rejections. -/
def covers (S : J → Finset (Row t)) (d : Gate) (v : Row t) (p : Plan t) :=
  ∃ j, v∈S j ∧ ∀ w∈S j, d (input v p) (label w)=true

theorem honest (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x))
    (v : Row t) (p : Plan t) : d (input v p) (label v)=true :=
  Plain.says_no (b _) ((Thread.missing (b _) _).mpr (highest (make v p))) _ (s _)

theorem lower_mem (b : ∀ x, Built x (g x)) (v : Row t) (p : Plan t) (w : Row t)
    (ne : w≠v) (pass : (make v p).fits (flatten w))
    (yes : d (input v p) (label w)=true) :
    label w ∈ TwistWord.surplus (input v p) (g (input v p)) (trim d) := by
  let r := make v p
  let x := panel r
  obtain ⟨u,n,k,l⟩ := syntax_col r _ pass
  have pos : label w∈TwistWord.positive x (trim d) :=
    (Ambiguity.clean_mem (d:=d) (source r) (label w)).mpr (.inr
      (Ambiguity.upper_mem.mpr ⟨⟨k,n,yes⟩,l⟩))
  have ok := (b x).2.1 (label w) |>.mpr u.1
  have h : Shores.hole (g x) (label v) := (Thread.missing (b x) _).mpr (highest r)
  have live : Stars.live (g x) (label w) :=
    Classical.byContradiction fun q => ne (key ((Thread.singleton (b x) h _).mp ⟨ok,q⟩))
  exact Finset.mem_filter.mpr ⟨pos,live⟩

def substantial (g : W → W) (d : Gate) (v : Row t) (p : Plan t) :=
  let x := input v p
  let r := excess d (old v p)
  2^t≤r ∧ r≤(TwistWord.surplus x (g x) d).card ∧
  1+2*r≤price x (g x) (d x) ∧
  price x (g x) (Ambiguity.gate d x)=1+2*r ∧
  Ambiguity.total (Ambiguity.gate d) x=15*(1+2*r)^2 ∧
  ∀ i : Corner, Brunnian.magnus 4 (TwistWord.whole x (g x) (trim d) i)= -(r:ℤ) ∧
    Jones.Laurent.Coefficient (TwistWord.gain x (g x) (trim d) i) (-48*(r:ℤ)^2) ∧
    TwistWord.gain x (g x) (trim d) i≠0 ∧
    Brunnian.groupWord (TwistWord.whole x (g x) (trim d) i)≠1

theorem attained (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x))
    (v : Row t) (p : Plan t) (many : 2^t ≤ excess d (old v p)) :
    substantial g d v p := by
  let z := old v p
  let x := Guard.word z
  obtain ⟨_,c,e,_⟩ := Ambiguity.exact b s z
  obtain ⟨l,u,h⟩ := Ambiguity.cash b s z
  refine ⟨many,c,l.ge.trans u,l,h,fun i => ?_⟩
  have m : TwistWord.index x (trim d)= -(excess d z:ℤ) := by unfold x;omega
  have q := TwistWord.coefficient (b x) (trim d) i
  rw [m,neg_sq] at q
  have no : TwistWord.index x (trim d)≠0 := by
    have a : 0<excess d z := (Nat.two_pow_pos _).trans_le many
    omega
  obtain ⟨j,k⟩ := TwistWord.collapse (b x) (trim d) i
  exact ⟨(TwistWord.entry (b x) _ i).trans m,q,mt j.mp no,mt k.mp no⟩

theorem winner (pos : 0<t) (S : J → Finset (Row t)) (room : Fintype.card J*(4*t)<2^t) :
    ∃ (v : Row t) (p : Plan t), ∀ (g : W → W), (∀ x, Built x (g x)) →
      ∀ d : Gate, (∀ x, sound x (g x) (d x)) → covers S d v p → substantial g d v p := by
  obtain ⟨v,p,all⟩ := certify pos S room
  refine ⟨v,p,fun g b d s h => attained b s v p ?_⟩
  obtain ⟨j,m,u⟩ := h
  let usable := (S j).filter (fun w => w≠v ∧ (make v p).fits (flatten w))
  have sub : usable.image label ⊆ TwistWord.surplus (input v p) (g (input v p)) (trim d) := by
    intro a q
    obtain ⟨w,t,rfl⟩ := Finset.mem_image.mp q
    obtain ⟨inS,ne,pass⟩ := Finset.mem_filter.mp t
    exact lower_mem b v p w ne pass (u w inS)
  have z := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ key] at z
  rw [(Ambiguity.exact b s _).1]
  exact (all j m).trans z

end
end KnotRoundTrip.Next.Fan
