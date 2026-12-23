import FiberPrice

/-! Give the observer the root plus all eight joint row reports and
all 64 native slot reports, on BOTH the named and backup panels.
No private address is passed in addition to those reports. -/
namespace BarrierRoundTrip.Thread
open Complexity SecondExchange LivePairs FixedTests
open Shores (span)
open Stars (W)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

abbrev I := Slot 7
abbrev Report := (I → List ℕ) × (I → I → List ℕ)
def record (k : ℕ) (y : W) (A : Panel 7) : Report :=
  (fun i => obs k (packed (Static.base y)) (A i),
    fun i j => view k (cell (Static.base y) A i j))

def see (k : ℕ) (y a : W) :=
  (y,record k y (Static.main a),record k y (Static.other a))

def Strong (x y : W) := Built x y ∧ ∃ φ : SAT.CNF, y = Static.pack φ (span x)

theorem program : ∃ g ∈ FP, ∀ x, Strong x (g x) := by
  have mem : source ∈ NP := exists_bound radius matrix_P
  obtain ⟨N,q,run⟩ := AddressNormal.machine mem
  let φ := fun x => AddressNormal.program N q x (span x)
  have even (x : W) : span x % 2=0 := by unfold span;omega
  have fp : (fun x => (φ x).encode) ∈ FP :=
    TapeCuts.free_fp N q (mem_FP_pair id_mem_FP (constFn_mem_FP [])) Shores.span_fp
      (by intro x;unfold span;omega)
  refine ⟨fun x => Static.pack (φ x) (span x),Static.pack_fp fp Shores.span_fp,fun x => ?_⟩
  have size : span x ≤ (φ x).encode.length := TapeCuts.address_fits _ _ _ _
  have length := Stars.fixed_length (φ x) (span x)
  refine ⟨⟨?_,length,?_⟩,_,rfl⟩
  · intro a v
    have len := (length a).mp v
    have all := Cut.read_cut (φ x) _ size (even x) a len odd_k15 odd_k15
    rw [Static.base_pack]
    exact ⟨(Static.valid_iff _ _ size (even x) a).mpr len,
      ((Static.full _ _ size (even x)).1 a len).2.2.1,Cut.address (φ x) _ size a len,all.2.2.2.2.2.1⟩
  · intro a v
    have len := (length a).mp v
    have h := AddressNormal.arithmetic (q:=q) run x a
    rw [len] at h
    exact (Stars.support _ _ size a len).trans (h.trans (source_pair x a))

theorem same_slots (z p a b : W) (len : p.length = 8) (h : PairedCone.Alternate a b) :
    view 2 (z,p++a) = view 2 (z,p++b) := by
  apply PairedCone.same
  change PairedCone.Alternate (p++a) (p++b)
  obtain ⟨same,even,odd⟩ := h
  refine ⟨by simp only [List.length_append,same],
    by rw [List.length_append,len];omega,?_⟩
  intro j parity
  by_cases small : j < p.length
  · rw [List.getElem?_append_left small,List.getElem?_append_left small]
  · have ge := Nat.le_of_not_lt small
    rw [List.getElem?_append_right ge,List.getElem?_append_right ge]
    exact odd _ (by omega)

theorem paired_record {c : Corner → W} (hc : Static.template c)
    (φ : SAT.CNF) (a b : W) (h : PairedCone.Alternate a b) :
    record 2 (Static.pack φ a.length) (Static.rows c a) =
      record 2 (Static.pack φ a.length) (Static.rows c b) := by
  unfold record
  rw [Static.base_pack]
  exact Prod.ext (funext fun i => Static.common_rows hc hc φ _ a b rfl h.1.symm i i)
    (funext fun _ => funext fun _ => same_slots _ _ a b (hc.1 _) h)

theorem same {x y a b : W} (h : Strong x y) (ha : a ∈ ports x)
    (eq : PairedCone.Alternate a b) : see 2 y a = see 2 y b := by
  obtain ⟨φ,rfl⟩ := h.2
  rw [← allowed.mp ha]
  exact Prod.ext rfl (Prod.ext (paired_record Static.first φ _ _ eq)
    (paired_record Static.second φ _ _ eq))

theorem partners_indistinguishable {x y a : W} (h : Strong x y) (ha : a ∈ ports x) :
    see 2 y a = see 2 y (flip a) := by
  apply same h ha
  refine ⟨(len_flip a).symm,by rw [allowed.mp ha,span];omega,?_⟩
  intro j odd
  cases a with
  | nil => rfl
  | cons c v =>
    cases j with
    | zero => contradiction
    | succ j => rfl

abbrev V (n : ℕ) := Fin n → Bool

def vary {n : ℕ} (a : W) (v : V n) : W :=
  List.ofFn fun j : Fin (2*n) =>
    if j.val%2=0 then v ⟨j.val/2,by omega⟩ else a[j.val]?.getD false

theorem inject (n : ℕ) (a : W) : Function.Injective (vary (n:=n) a) := by
  intro u v e
  have f := List.ofFn_injective e
  funext i
  have h := congrFun f (⟨2*i.val,by omega⟩ : Fin (2*n))
  simp only [Nat.mul_mod_right,ite_true] at h
  have pos : (⟨2*i.val/2,by omega⟩ : Fin n) = i := Fin.ext (by simp)
  simpa only [pos] using h

theorem agree {n : ℕ} (a : W) (v : V n) (size : a.length=2*n) :
    PairedCone.Alternate a (vary a v) := by
  refine ⟨by rw [vary,List.length_ofFn,size],by omega,?_⟩
  intro j odd
  by_cases small : j < 2*n
  · have le : j < a.length := by omega
    simp only [vary,List.getElem?_ofFn,dite_eq_left small,odd,show ¬ (1:ℕ)=0 by decide,
      ite_false,List.getElem?_eq_getElem le,Option.getD_some]
  · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [vary,List.length_ofFn];omega)]

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.program
#print axioms BarrierRoundTrip.Thread.same
#print axioms BarrierRoundTrip.Thread.partners_indistinguishable
#print axioms BarrierRoundTrip.Thread.inject
#print axioms BarrierRoundTrip.Thread.agree
