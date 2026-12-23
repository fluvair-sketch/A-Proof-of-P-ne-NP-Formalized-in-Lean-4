import OwnNeedleMain

/-! Exact compatibility threshold on this family. A probe may
contain any fixed public data (including all row spellings), but
its initial state must be independent of the selected input. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

variable {j : ℕ} {A : TM j} {x : Qualified A} {D : Finset ℕ}
    {base : Bits} {site : ℕ → ℕ} {G : ℕ → RawCircuit} {row : ℕ → Bits}

def scan (site : ℕ → ℕ) (row : ℕ → Bits) (l : List ℕ) : Probe (List ℕ) Bits where
  boot := l
  out
    | [i] => some (row i)
    | _ => none
  ask
    | [] => 0
    | i::_ => site i
  next q b :=
    match q with
    | [] => []
    | i::tail => if b=some false then [i] else tail

theorem scan_one (c : Bits) (k l : ℕ) (ys : List ℕ) (t : ℕ) :
    (scan site row (k::l::ys)).answer c (t+1)=
      (scan site row (if c[site k]?=some false then [k] else l::ys)).answer c t := by
  let P := scan site row (k::l::ys)
  let Q := scan site row (if c[site k]?=some false then [k] else l::ys)
  have states (t) : P.state c (t+1)=Q.state c t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Probe.state,ih]
      rfl
  unfold Probe.answer
  rw [show (scan site row (k::l::ys)).state c (t+1)=_ from states t]
  rfl

namespace Test
variable (h : Test A x D base site G row)
include h

theorem site_answer {i k : ℕ} (hi : i∈D) (hk : k∈D) :
    (encodedFamily G i)[site k]?=some false ↔ k=i := by
  by_cases eq : k=i
  · subst k
    exact iff_of_true (h.one _ hi).1.2.1 rfl
  have neq : site k≠site i := fun e => eq (h.family.inj hk hi e)
  rw [encodedFamily,(h.one _ hi).1.2.2.2 _ neq,(h.one _ hk).1.2.2.1]
  simp [eq]

theorem scan_ok {i : ℕ} (hi : i∈D) (l : List ℕ) (inside : ∀ k∈l, k∈D)
    (mem : i∈l) :
    (scan site row l).answer (encodedFamily G i) (l.length-1)=some (row i) := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    have hk := inside k List.mem_cons_self
    cases l with
    | nil =>
      obtain rfl := List.mem_singleton.mp mem
      rfl
    | cons a l =>
      rw [List.length_cons,List.length_cons,Nat.add_sub_cancel,scan_one]
      by_cases e : k=i
      · subst k
        rw [ite_eq_left ((h.site_answer hi hi).mpr rfl)]
        exact (scan site row [i]).frozen (t:=0) rfl (Nat.zero_le _)
      rw [ite_eq_right (mt (h.site_answer hi hk).mp e)]
      have tail := ih (fun j m => inside j (List.mem_cons_of_mem _ m))
        ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
      simpa only [List.length_cons,Nat.add_sub_cancel] using tail

theorem exact_iff (t : ℕ) :
    (∃ (σ : Type) (P : Probe σ Bits), ∀ i∈D,
       done P (encodedFamily G) (wrong ((Own.family A).packet x) G) i t)
      ↔ D.card≤t+1 := by
  constructor
  · rintro ⟨_,P,g⟩
    have subset : D⊆wins P D (encodedFamily G) (wrong ((Own.family A).packet x) G) t :=
      fun i m => Finset.mem_filter.mpr ⟨m,g i m⟩
    exact (Finset.card_le_card subset).trans (h.adaptive P t)
  intro capacity
  let P := scan site row D.toList
  refine ⟨List ℕ,P,fun i m => ⟨row i,?_,(h.sole m _).mpr rfl⟩⟩
  have out := h.scan_ok m D.toList (fun _ e => Finset.mem_toList.mp e) (Finset.mem_toList.mpr m)
  exact P.frozen out (by rw [Finset.length_toList];omega)

end Test
end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.Test.site_answer
#print axioms CoastlineQ.Own.Needle.Test.scan_ok
#print axioms CoastlineQ.Own.Needle.Test.exact_iff
