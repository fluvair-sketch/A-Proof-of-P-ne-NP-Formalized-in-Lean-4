import OrderWires

/-! A concrete set of 1+n different high assignments. Every pair
differs on a variable actually used in both printed formulas.
All project onto the very same base assignment. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Shores (payload span)
open TapeCuts (skip)
open scoped Classical
noncomputable section

def single (z : W) (i : ℕ) :=
  ticket ++ (List.replicate (site z i-3) false ++ [true])
def sample (z : W) : ℕ → W
  | 0 => ticket
  | i+1 => single z i
def name (z : W) (i : ℕ) := Shape.encode (span (code false z)) (sample z i)

theorem position (z : W) (i : ℕ) : 3<site z i := by unfold site start;omega
theorem length_single (z : W) (i : ℕ) : (single z i).length=site z i+1 := by
  have h := position z i
  simp only [single,List.length_append,List.length_replicate,ticket,List.length_cons,
    List.length_nil];omega

theorem bit_at (z : W) (i j : ℕ) :
    Assignment.get (sample z i) (site z j)=true ↔ i=j+1 := by
  have v := position z j
  cases i with
  | zero =>
    rw [sample,Assignment.get_of_length_le (show ticket.length≤site z j from v.le)]
    simp
  | succ i =>
    have p : 3<site z i := position _ _
    let u := ticket++List.replicate (site z i-3) false
    have l : u.length=site z i := by
      simp only [u,List.length_append,List.length_replicate,ticket,List.length_cons,
        List.length_nil];omega
    rw [sample,single,←List.append_assoc]
    change Assignment.get (u++[true]) (site z j)=true ↔ _
    by_cases e : i=j
    · subst j;rw [←l,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self];exact iff_of_true rfl rfl
    have n : site z i≠site z j := by unfold site;omega
    by_cases q : site z i<site z j
    · rw [Assignment.get_of_length_le (by rw [List.length_append,List.length_singleton];omega)]
      exact iff_of_false Bool.false_ne_true (by omega)
    have h : site z j<u.length := by omega
    have m : ticket.length≤site z j := v.le
    rw [Assignment.get,List.getElem?_append_left h]
    unfold u
    rw [List.getElem?_append_right m,List.getElem?_replicate]
    split <;> exact iff_of_false Bool.false_ne_true (by omega)

theorem inject (z : W) : Function.Injective (sample z) := by
  intro i j e
  have v (l : ℕ) : i=l+1 ↔ j=l+1 := by rw [←bit_at z i l,←bit_at z j l,e]
  cases i <;> cases j
  · rfl
  · rename_i b;exact (v b).mpr rfl
  · rename_i a;exact ((v a).mp rfl).symm
  next a b => exact (v b).mpr rfl

theorem is_witness {w : W} (d : Bool) {i : ℕ} (l : i<w.length+2) :
    let z := Free.board w
    ThreeSAT.Witness (code d z) (sample z i) := by
  let z := Free.board w
  cases i with
  | zero => exact (output _ _).1
  | succ i =>
    have h := used (w:=w) (i:=i) (by omega)
    let u := single z i
    let a := Assignment.get u
    have len : u.length≤cut z := (length_single z i).trans_le h.2.1
    have e : skip (cut z) a=zero := by
      funext j;exact Assignment.get_of_length_le (len.trans (Nat.le_add_left _ _))
    have blank : project z a=zero := by
      rw [project,e];funext j;simp [Chambers.trim,Chambers.zero]
    have f : a 3=false := by
      have v := position z i
      change Assignment.get (List.replicate (site z i-3) false ++ [true]) 0=false
      have r : 0<(List.replicate (site z i-3) false).length := by rw [List.length_replicate];omega
      rw [Assignment.get,List.getElem?_append_left r,List.getElem?_replicate,
        ite_eq_left (show 0<site z i-3 by omega)];rfl
    have p : CNF.evalTotal (skip 2 a) (NameSwap.pivot (data z))=true := by
      rw [show data z=Free.code w from Free.public_data _]
      exact Free.good w f
    have ok : CNF.evalTotal a (print d z)=true := by
      rw [eval,rest,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
        test,TapeCuts.eval_shift,TapeCuts.eval_shift,e]
      exact ⟨⟨rfl,by cases d <;> rfl⟩,⟨p,NameSwap.blank _⟩,fun _ => blank⟩
    have r : cut z ≤ width (print d z) := by
      have m := room d z
      have q : width (print d z)=width (form d z) :=
        congrArg (·+1) ((Ordered.len d z).trans (Spot.unchanged d z).symm)
      rw [q];omega
    exact ⟨⟨_,rfl,len.trans r,ok⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (exact _ _)⟩

theorem high_all (z : W) (i : ℕ) : Spot.wire (sample z i)=true := by cases i <;> rfl

theorem actual {w : W} {i j : ℕ} (p : i<w.length+2) (q : j<w.length+2) (n : i≠j) :
    let z := Free.board w
    ∃ k, (∀ d, occurs (print d z) k) ∧
      Assignment.get (sample z i) k≠Assignment.get (sample z j) k := by
  let z := Free.board w
  obtain ⟨a,h,r⟩ : ∃ a, a<w.length+1 ∧ ((i=a+1 ∧ j≠a+1) ∨ (i≠a+1 ∧ j=a+1)) := by
    by_cases v : 0 < i
    · exact ⟨i-1,by omega,.inl ⟨by omega,by omega⟩⟩
    exact ⟨j-1,by omega,.inr ⟨by omega,by omega⟩⟩
  refine ⟨_,(used h).2.2,?_⟩
  intro e
  have eq : i=a+1 ↔ j=a+1 := by rw [←bit_at z i a,←bit_at z j a,e]
  tauto

end
end KnotRoundTrip.Next.Spot.Ordered
