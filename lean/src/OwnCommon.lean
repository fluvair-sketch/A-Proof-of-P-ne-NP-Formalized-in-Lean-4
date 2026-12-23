import OwnAnchorRule
import OwnFusion

/-! A joint failure for a priced collection of independent
inductive circuits. The old tape addresses are now constants of
the source machine; the old time need not be fixed across collections. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) {ι : Type}

def positioned (x : Qualified A) (t : ℕ) (m : Meta (machine A).toTM.Q) :=
  t<(packet A x).d ∧ m.state=(zones A).readHi ∧ m.workHead=verdictAddr j ∧
    NativeFits (packet A x).w t m (high (verdictAddr j))

def portfolio (x : Qualified A) (s : Finset ι) (C : ι → RawCircuit) :=
  (∀ i∈s, candidate (packet A x) (C i)) ∧
    128*(∑ i∈s, tally (C i))^2≤(length A x)^3

def shared (x : Qualified A) (s : Finset ι) (C : ι → RawCircuit) :=
  ∃ t m, positioned A x t m ∧ ∀ i∈s,
    inv (packet A x) (C i) t m (high (verdictAddr j)) ink=true

theorem at_once :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∀ (ι : Type) (s : Finset ι) (C : ι → RawCircuit),
        portfolio A x s C → shared A x s C := by
  obtain ⟨k,H,shields⟩ := Anchor.bound A
  obtain ⟨J,failures⟩ := forced A
  refine ⟨max (max H J) (ample 16 k),fun x large ι s C h => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp large
  obtain ⟨u,v⟩ := max_le_iff.mp a
  obtain ⟨D,⟨w,hD,ok⟩,fee⟩ := shields x u
  obtain ⟨G,⟨wf,safe⟩,cost,checks⟩ := fuse_many (P:=packet A x) (D:=D) ⟨w,hD⟩ s C h.1
  let z := ∑ i∈s, tally (C i)
  have small : 8*16*(z*z)≤(length A x)^3 := by simpa only [z,pow_two] using h.2
  have charge := raw_charge (w:=(packet A x).w) rfl b small wf
    (by change G.length≤D.length+z at cost;omega)
  obtain ⟨t,m,l,q,p,read⟩ := (failures x v).2 G ⟨wf,safe,charge⟩
  obtain ⟨test,all⟩ := (checks _ _ _ _).mp read
  have pos := Anchor.pins A (ok _ _ _ _ p test) q
  rw [pos] at p all
  exact ⟨t,m,⟨l,q,pos,p⟩,all⟩

theorem singleton {x : Qualified A} {C : RawCircuit}
    (h : candidate (packet A x) C) (bill : 1024*C.encode.length≤(length A x)^3)
    (big : 8≤length A x) :
    portfolio A x ({()} : Finset Unit) (fun _ => C) := by
  refine ⟨fun _ _ => h,?_⟩
  simp only [Finset.sum_singleton,tally]
  have q := Nat.sqrt_le' (2*C.encode.length)
  have a := Nat.pow_le_pow_left big 3
  have le : (Nat.sqrt (2*C.encode.length)+1)^2≤2*(Nat.sqrt (2*C.encode.length))^2+2 := by
    generalize Nat.sqrt _ = t
    cases t with
    | zero => decide
    | succ p => nlinarith
  omega

theorem fixed_cells :
    ∃ N, ∀ x : Qualified A, N≤length A x →
    ∀ C, candidate (packet A x) C → 1024*C.encode.length≤(length A x)^3 →
      ∃ t m, positioned A x t m ∧ inv (packet A x) C t m (high (verdictAddr j)) ink=true := by
  obtain ⟨N,h⟩ := at_once A
  refine ⟨max N 8,fun x large C w cost => ?_⟩
  obtain ⟨b,v⟩ := max_le_iff.mp large
  obtain ⟨t,m,p,hit⟩ := h x b Unit {()} (fun _ => C) (singleton A w cost v)
  exact ⟨t,m,p,hit () (Finset.mem_singleton_self _)⟩
end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.at_once
#print axioms CoastlineQ.Own.fixed_cells
