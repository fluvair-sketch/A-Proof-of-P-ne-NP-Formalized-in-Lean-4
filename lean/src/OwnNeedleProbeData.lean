import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find

/-! Deterministic adaptive bit probes. The state type is unrestricted
so the entire answer history and any public data may be stored.
One round either reads an optional bit at an arbitrary address or
keeps a previously returned answer. An out-of-bounds read gives none.
Only the first return counts. -/
namespace CoastlineQ.Own.Needle
open scoped Classical
noncomputable section

abbrev Bits := List Bool

structure Probe (σ Y : Type) where
  boot : σ
  out : σ → Option Y
  ask : σ → ℕ
  next : σ → Option Bool → σ

variable {σ Y : Type}

namespace Probe
variable (P : Probe σ Y)

def step (x : Bits) (q : σ) : σ :=
  match P.out q with
  | some _ => q
  | none => P.next q (x[P.ask q]?)

def state (x : Bits) : ℕ → σ
  | 0 => P.boot
  | t+1 => P.step x (state x t)

def answer (x : Bits) (t : ℕ) := P.out (P.state x t)

def used (x : Bits) : ℕ → Finset ℕ
  | 0 => ∅
  | t+1 => match P.answer x t with
    | some _ => used x t
    | none => insert (P.ask (P.state x t)) (used x t)

/-- For a terminating input this is exactly the number of probes
before the result, including repeats. The default on diverging
inputs is not used by the lower bounds. -/
def depth (x : Bits) :=
  if h : ∃ t, P.answer x t≠none then Nat.find h else 0

theorem frozen {x : Bits} {y : Y} {t u : ℕ}
    (e : P.answer x t=some y) (le : t≤u) : P.answer x u=some y := by
  induction u,le using Nat.le_induction with
  | base => exact e
  | succ i _ ih =>
    change P.out (P.state x i)=some y at ih
    rw [answer,state,step,ih]
    exact ih

theorem exact {x : Bits} {y : Y} {t : ℕ} (e : P.answer x t=some y) :
    P.depth x≤t ∧ P.answer x (P.depth x)=some y ∧
      ∀ i<P.depth x, P.answer x i=none := by
  have hit : P.answer x t≠none := by rw [e];simp
  have h : ∃ t, P.answer x t≠none := ⟨_,hit⟩
  rw [depth,dite_eq_left h]
  have l := Nat.find_min' h hit
  refine ⟨l,?_,fun i s => Classical.byContradiction (Nat.find_min h s)⟩
  obtain ⟨b,p⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec h)
  exact p.trans ((P.frozen p l).symm.trans e)

theorem size (x : Bits) (t : ℕ) : (P.used x t).card≤t := by
  induction t with
  | zero => exact le_rfl
  | succ i ih =>
    rw [used]
    split
    · exact ih.trans (Nat.le_succ _)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

/-- Equality is needed only at the locations adaptively chosen on x.
There is no promise that x itself is a permissible instance. -/
theorem agree {x z : Bits} {t : ℕ} (eq : ∀ k∈P.used x t, z[k]?=x[k]?) :
    P.state z t=P.state x t := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [used] at eq
    rw [state,state]
    cases h : P.answer x i with
    | some y =>
      rw [h] at eq
      change P.out (P.state x i)=some y at h
      rw [ih eq,step,step,h]
    | none =>
      rw [h] at eq
      have prior := ih (fun k m => eq k (Finset.mem_insert_of_mem m))
      have read := eq _ (Finset.mem_insert_self ..)
      change P.out (P.state x i)=none at h
      rw [prior,step,step,h,read]

end Probe

/-- No lower bound on the distance to the baseline is assumed.
The statement even allows different lengths if the optional-bit
equality holds off the one designated address. -/
structure Family (D : Finset ℕ) (code : ℕ → Bits) (baseline : Bits) (loc : ℕ → ℕ) : Prop where
  off : ∀ i∈D, ∀ k, k≠loc i → (code i)[k]?=baseline[k]?
  inj : Set.InjOn loc (↑D : Set ℕ)

def Separate (D : Finset ℕ) (ok : ℕ → Y → Prop) :=
  ∀ i∈D, ∀ j∈D, ∀ y, ok i y → ok j y → i=j

def done (P : Probe σ Y) (code : ℕ → Bits) (ok : ℕ → Y → Prop) (i t : ℕ) :=
  ∃ y, P.answer (code i) t=some y ∧ ok i y

def solves (P : Probe σ Y) (D : Finset ℕ) (code : ℕ → Bits) (ok : ℕ → Y → Prop) :=
  ∀ i∈D, ∃ t, done P code ok i t

def wins (P : Probe σ Y) (D : Finset ℕ) (code : ℕ → Bits) (ok : ℕ → Y → Prop) (t : ℕ) :=
  D.filter (fun i => done P code ok i t)

variable {D : Finset ℕ} {code : ℕ → Bits} {baseline : Bits} {loc : ℕ → ℕ}
    {ok : ℕ → Y → Prop} {P : Probe σ Y} {i t : ℕ}

theorem solves.at_depth (h : solves P D code ok) (m : i∈D) :
    done P code ok i (P.depth (code i)) := by
  obtain ⟨u,y,e,v⟩ := h i m
  exact ⟨y,(P.exact e).2.1,v⟩

theorem Family.equal (data : Family D code baseline loc) (m : i∈D)
    (miss : loc i∉P.used baseline t) :
    P.answer (code i) t=P.answer baseline t := by
  apply congrArg P.out
  apply P.agree
  intro k p
  exact data.off i m k (fun e => miss (e ▸ p))

theorem distinct {target : ℕ → Y} (inj : Set.InjOn target (↑D : Set ℕ)) :
    Separate D (fun i y => y=target i) := by
  intro i hi j hj y a b
  exact inj hi hj (a.symm.trans b)

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.Probe.agree
#print axioms CoastlineQ.Own.Needle.Probe.exact
