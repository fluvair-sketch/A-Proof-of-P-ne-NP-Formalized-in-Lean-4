import SMotion

/-! A detecting word for one data strand. Only whole input colours,
the identity and the 15 actual transpositions, need to be considered.
All equations here are on group elements, before counting. -/
namespace KnotRoundTrip.Next.Universal.Hide
open Switch (Code byWord turned rho d z)
open Frame (Ref joins)
open KnotRoundTrip.Next.Universal.Small (Shade flux)
open Palette (indexing Edge)
open scoped Classical
noncomputable section

def one := rho++d
def rot := d++z
def rot4 := one++[(3,true),(2,true),(4,true),(3,true)]
def D := Universal.D true
def A := Universal.A true

set_option maxRecDepth 65536 in
theorem constants (s : Bool) :
    value (turned ref s) one=ref 1 ∧
    value (turned ref s) rot=ref 0*ref 1*ref 2 ∧
    value (turned ref s) rot4=relabel ∧
    turned ref s 2=ref 2 := by
  have e : ∀ s : Bool, ∀ j : Fin 6,
      value (turned ref s) one j=ref 1 j ∧
      value (turned ref s) rot j=(ref 0*ref 1*ref 2) j ∧
      value (turned ref s) rot4 j=relabel j ∧ turned ref s 2 j=ref 2 j := by
    decide +kernel
  exact ⟨Equiv.ext (fun i => (e s i).1),Equiv.ext (fun i => (e s i).2.1),
    Equiv.ext (fun i => (e s i).2.2.1),Equiv.ext (fun i => (e s i).2.2.2)⟩

def joinAux (a b : S) := conj (ref 1) (Small.commutator a (conj relabel b))
def start (v w c : S) := Small.commutator v c*conj w (Small.commutator v c)
theorem localRules :
    start (ref 1) (ref 0*ref 1*ref 2) (ref 0)=A ∧ joinAux A A=A ∧ conj relabel A=D := by
  have e : ∀ i, start (ref 1) (ref 0*ref 1*ref 2) (ref 0) i=A i ∧
      joinAux A A i=A i := by decide +kernel
  exact ⟨Equiv.ext fun i => (e i).1,Equiv.ext fun i => (e i).2,rfl⟩

def test (v w u t : S) := Small.commutator (Small.commutator (v*w) u) t

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1300000 in
theorem detector (v : Shade) (b : Bool) :
    test (flux v) (bit b) D (ref 2)=1 ↔ flux v=bit b := by
  have f : ∀ (i : Fin 15) (b : Bool),
      (∀ j, test (Palette.label i) (bit b) D (ref 2) j=j) ↔
        ∀ j, Palette.label i j=bit b j := by decide +kernel
  have t : ∀ b : Bool, ¬∀ j, test 1 (bit b) D (ref 2) j=j := by decide +kernel
  cases v with
  | inl x =>
    obtain ⟨i,rfl⟩ := indexing.surjective x
    exact ⟨fun e => Equiv.ext ((f i b).mp (fun j => congrArg (fun p : S => p j) e)),
      fun e => Equiv.ext ((f i b).mpr (fun j => congrArg (fun p : S => p j) e))⟩
  | inr x =>
    refine iff_of_false (fun e => t b (fun j => congrArg (fun p : S => p j) e)) ?_
    intro e
    have eq : (1:S)=bit b := e
    have nz : ∀ c, ∃ i, (1:S) i≠bit c i := by decide +kernel
    obtain ⟨i,h⟩ := nz b
    exact h (congrArg (fun p : S => p i) eq)

theorem com (p x y : S) :
    Small.commutator (conj p x) (conj p y)=conj p (Small.commutator x y) := by
  unfold Small.commutator conj;group

theorem rotated (v : Shade) (b : Bool) (p : S) :
    test (flux v) (conj p (bit b)) (conj p D) (conj p (ref 2))=1 ↔
      flux v=conj p (bit b) := by
  let u := Small.move p⁻¹ v
  have t : flux v=conj p (flux u) := by
    rw [show flux u=conj p⁻¹ (flux v) from Small.tracks _ _,nest,mul_inv_cancel]
    simp [conj]
  have inj : Function.Injective (conj p) :=
    fun a b e => by simpa only [undo] using congrArg (conj p⁻¹) e
  rw [t,inj.eq_iff,test,←Frame.mult,com,com,←detector u b]
  have q : conj p 1=1 := by simp [conj]
  exact ⟨fun e => inj (e.trans q.symm),fun e => (congrArg (conj p) e).trans q⟩

end
end KnotRoundTrip.Next.Universal.Hide
