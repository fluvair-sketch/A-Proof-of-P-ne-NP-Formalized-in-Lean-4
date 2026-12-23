import Complexitylib.Models.TuringMachine.Oracle
import Complexitylib.Classes.P.Range
import Complexitylib.Classes.P.Pairing
import Complexitylib.Classes.P.DecisionFn
import Complexitylib.Classes.P.Cobham.Internal
import Complexitylib.SAT.Semantics
import Complexitylib.Classes.P.Iterate
import Complexitylib.Classes.P.Bridge
import Complexitylib.Classes.P.StringAccess

/-! Finite records in the ordinary FP class. An encoder e names a
value in X. Each operation is witnessed by one total FP function,
with correctness needed only on names. X need not be finite. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

abbrev W := List Bool

def emits {X : Type} (e f : X → W) := ∃ g∈FP, ∀ x, g (e x)=f x
def reads {X : Type} (e : X → W) (p : X → Prop) :=
  ∃ q, FPPred q ∧ ∀ x, q (e x) ↔ p x
def counts {X : Type} (e : X → W) (n : X → ℕ) :=
  ∃ q, UnaryFn q ∧ ∀ x, q (e x)=n x

variable {X : Type} {e f g : X → W} {p q : X → Prop} {m n : X → ℕ}

theorem source (e : X → W) : emits e e := ⟨id,id_mem_FP,fun _ => rfl⟩
theorem emits.const (e : X → W) (w : W) : emits e (fun _ => w) :=
  ⟨_,constFn_mem_FP w,fun _ => rfl⟩
theorem emits.of_eq (a : emits e f) (h : ∀ x, f x=g x) : emits e g := funext h ▸ a
theorem emits.post (a : emits e f) {u : W → W} (p : u∈FP) :
    emits e (fun x => u (f x)) := by
  obtain ⟨k,h,v⟩ := a
  exact ⟨_,mem_FP_comp h p,fun x => congrArg u (v x)⟩
theorem emits.pair (a : emits e f) (b : emits e g) :
    emits e (fun x => Complexity.pair (f x) (g x)) := by
  obtain ⟨k,h,v⟩ := a
  obtain ⟨l,r,t⟩ := b
  exact ⟨_,mem_FP_pair h r,fun x => congrArg₂ Complexity.pair (v x) (t x)⟩
theorem emits.left (a : emits e (fun x => Complexity.pair (f x) (g x))) : emits e f :=
  (a.post pairFst_mem_FP).of_eq fun _ => pairFst_pair _ _
theorem emits.right (a : emits e (fun x => Complexity.pair (f x) (g x))) : emits e g :=
  (a.post pairSnd_mem_FP).of_eq fun _ => pairSnd_pair _ _
theorem emits.size (a : emits e f) : counts e (fun x => (f x).length) := by
  obtain ⟨k,h,v⟩ := a
  exact ⟨_,UnaryFn.length h,fun _ => congrArg List.length (v _)⟩
theorem emits.fp {u : W → W} (t : u∈FP) {f : W → W} (a : emits u f) : f∈FP := by
  obtain ⟨k,h,v⟩ := a
  exact mem_FP_of_eq (mem_FP_comp t h) v
theorem emits.test (a : emits e f) {v : W → Prop} (p : FPPred v) :
    reads e (fun x => v (f x)) := by
  obtain ⟨k,h,d⟩ := a
  exact ⟨_,p.comp h,fun x => iff_of_eq (congrArg v (d x))⟩
theorem emits.equal (a : emits e f) (b : emits e g) : reads e (fun x => f x=g x) := by
  obtain ⟨k,h,v⟩ := a
  obtain ⟨l,r,t⟩ := b
  have short : ∀ z, (Cobham.eqFlag (k z) (l z)).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag (k z) (l z) with b|b <;> simp [b]
  have p := FPPred.of_bounded_key (eqFlagFn_mem_FP h r) short (fun s => s=[true])
  exact ⟨_,p,fun x => by rw [Cobham.eqFlag_eq_true_iff,v,t]⟩

theorem reads.triv (e : X → W) (p : Prop) : reads e (fun _ => p) :=
  ⟨_,FPPred.const p,fun _ => Iff.rfl⟩
theorem reads.iff (a : reads e p) (t : ∀ x, p x ↔ q x) : reads e q :=
  show reads e q from (show p=q from funext fun x => propext (t x)) ▸ a
theorem reads.both (a : reads e p) (b : reads e q) : reads e (fun x => p x ∧ q x) := by
  obtain ⟨_,u,h⟩ := a;obtain ⟨_,v,t⟩ := b
  exact ⟨_,u.and v,fun x => and_congr (h x) (t x)⟩
theorem reads.either (a : reads e p) (b : reads e q) : reads e (fun x => p x ∨ q x) := by
  obtain ⟨_,u,h⟩ := a;obtain ⟨_,v,t⟩ := b
  exact ⟨_,u.or v,fun x => or_congr (h x) (t x)⟩
theorem reads.neg (a : reads e p) : reads e (fun x => ¬p x) := by
  obtain ⟨_,u,h⟩ := a;exact ⟨_,u.not,fun x => not_congr (h x)⟩
theorem reads.ite (a : reads e p) (b : emits e f) (c : emits e g) :
    emits e (fun x => if p x then f x else g x) := by
  obtain ⟨t,u,h⟩ := a;obtain ⟨_,v,r⟩ := b;obtain ⟨_,w,l⟩ := c
  exact ⟨_,u.ite_mem_FP v w,fun x => by simp only [h,r,l]⟩
theorem reads.final {u : W → W} {b : W → Prop} (p : reads u b) (v : u∈FP) :
    FPPred b := by
  obtain ⟨_,h,t⟩ := p;exact (h.comp v).of_iff t

def rule (n : ℕ) := List.replicate n true
theorem from_rule (a : emits e (fun x => rule (m x))) : counts e m := by
  obtain ⟨_,u,h⟩ := a.size
  exact ⟨_,u,fun x => (h x).trans List.length_replicate⟩
theorem counts.emit (a : counts e m) : emits e (fun x => rule (m x)) := by
  obtain ⟨_,h,t⟩ := a
  exact ⟨_,h.mem_FP,fun x => congrArg rule (t x)⟩
theorem counts.const (e : X → W) (n : ℕ) : counts e (fun _ => n) :=
  ⟨_,UnaryFn.const n,fun _ => rfl⟩
theorem counts.add (a : counts e m) (b : counts e n) : counts e (fun x => m x+n x) := by
  obtain ⟨_,v,u⟩ := a;obtain ⟨_,r,t⟩ := b
  exact ⟨_,v.add r,fun x => congrArg₂ (·+·) (u x) (t x)⟩
theorem counts.sub (a : counts e m) (b : counts e n) : counts e (fun x => m x-n x) := by
  obtain ⟨_,v,u⟩ := a;obtain ⟨_,r,t⟩ := b
  exact ⟨_,v.sub r,fun x => congrArg₂ (·-·) (u x) (t x)⟩
theorem counts.equal (a : counts e m) (b : counts e n) : reads e (fun x => m x=n x) := by
  obtain ⟨_,v,u⟩ := a;obtain ⟨_,r,t⟩ := b
  exact ⟨_,FPPred.eq v r,fun x => by rw [u,t]⟩
theorem counts.lt (a : counts e m) (b : counts e n) : reads e (fun x => m x<n x) := by
  obtain ⟨_,v,u⟩ := a;obtain ⟨_,r,t⟩ := b
  exact ⟨_,FPPred.lt v r,fun x => by rw [u,t]⟩
theorem bit (a : emits e f) (b : counts e n) :
    reads e (fun x => Assignment.get (f x) (n x)=true) := by
  obtain ⟨_,v,u⟩ := a;obtain ⟨_,r,t⟩ := b
  exact ⟨_,FPPred.getBit v r,fun x => by simp only [u,t,Assignment.get]⟩

end
end KnotRoundTrip.Next.Sparse
