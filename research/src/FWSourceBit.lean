import FWSourceSlack

/-! Exact cost of one more target. Keep the cut policy and the observation
    model explicit. The all-zero branch is attainable on a diagonal cell. -/
namespace FinalWeave.SourceView
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open Feedback.Native (defend)
open Pairs (Input)
open SquareMask (Idx probe)
open scoped Classical
noncomputable section
variable {E h b a n l : ℕ} {m : Cube.Machines} {q : Process m} {p : Bits}
    {B : Port.Board E} {T : Finset Bits} (r : Record q m.A l B)

def joint_at (h b : ℕ) (row : Idx E → Bits) (new : Bits) (v : Input h) :=
  ∃ (ask : ∀ k : Fin h, Input k.val → ℕ) (hist : Idx E → Input h)
    (tag : Idx E → Input b) (read : Input h → Input b → Bits) (t : Input b),
    (∀ x k, hist x k = probe r (SquareMask.index E x)
      (ask k (fun u => hist x (Fin.castLE k.isLt.le u)))) ∧
    (∀ x, read (hist x) (tag x)=row x) ∧ read v t=new

variable {row : Idx E → Bits} {new : Bits}

theorem upper_one (wide : 0<E) (few : a≤E) (enough : 2*E-a<b)
    (row : Idx E → Bits) (new : Bits) (v : Input (2^a-1)) :
    joint_at r (2^a-1) b row new v := by
  obtain ⟨ask,hist,law,tag,read,ok⟩ :=
    (SquareMask.sharp (b:=2*E-a) r wide few).mpr le_rfl
  have space : Fintype.card (Bool × Input (2*E-a)) ≤ Fintype.card (Input b) := by
    simp only [Input,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [Nat.mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) enough
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le space
  let extra := enc (true,fun _ => false)
  let lookup := fun y (z : Bool × Input (2*E-a)) => if z.1 then new else row (read y z.2)
  let decode := fun y => Function.extend enc (lookup y) (fun _ => [])
  refine ⟨ask,hist,fun i => enc (false,tag i),decode,extra,law,fun i => ?_,?_⟩
  · have eq := enc.injective.extend_apply (lookup (hist i)) (fun _ => []) (false,tag i)
    exact eq.trans (congrArg row (ok i))
  exact enc.injective.extend_apply (lookup v) (fun _ => []) (true,fun _ => false)

theorem zero_iff (wide : 0<E) (few : a≤E) (distinct : Function.Injective row)
    (outside : ∀ i, new≠row i) :
    joint_at r (2^a-1) b row new (fun _ => false) ↔ 2*E-a<b := by
  refine ⟨?_,fun le => upper_one r wide few le row new _⟩
  rintro ⟨ask,hist,tag,read,v,law,old,given⟩
  have le := (SquareMask.sharp r wide few).mp
    ⟨ask,hist,law,(read_iff distinct hist b).mp ⟨tag,read,old⟩⟩
  by_contra! stop
  have eq : (2^E)^2=(2^a-1+1)*2^b := by
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _),←pow_mul,←pow_add,
      show a+b=E*2 by omega]
  obtain ⟨i,_,_,hit⟩ := SquareMask.extra r ask hist law eq tag read row distinct old v
  exact outside i (given.symm.trans hit)

theorem one_cut_iff (wide : 0<E) (distinct : Function.Injective row)
    (outside : ∀ i, new≠row i) (v : Input 1) :
    joint_at r 1 b row new v ↔ 2*E ≤ b := by
  constructor
  · rintro ⟨ask,hist,tag,read,t,law,old,given⟩
    let key := fun i => (hist i,tag i)
    have unique : Function.Injective key := by
      intro i j h
      exact distinct ((old i).symm.trans ((congrArg₂ read (congrArg Prod.fst h)
        (congrArg Prod.snd h)).trans (old j)))
    have miss : ¬Function.Surjective key := by
      intro all
      obtain ⟨i,eq⟩ := all (v,t)
      exact outside i (given.symm.trans
        ((congrArg₂ read (congrArg Prod.fst eq.symm)
          (congrArg Prod.snd eq.symm)).trans (old i)))
    have small : Fintype.card (Idx E) < Fintype.card (Input 1 × Input b) :=
      lt_of_le_of_ne (Fintype.card_le_of_injective key unique)
        (fun eq => miss ((Fintype.bijective_iff_injective_and_card key).mpr ⟨unique,eq⟩).2)
    simp only [Idx,Input,Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_bool,←pow_mul,←pow_add] at small
    have less := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp small
    omega
  intro enough
  exact upper_one r wide (by omega : 1≤E) (by omega : 2*E-1<b) row new v

theorem terminal_bit (panel : SourcePanel.Real q p n T E) (wide : 0<E) (few : a≤E) :
    let target : Idx E → Bits := actualTarget q p
    let out := defend m.R.fn p (SourcePanel.lastCode q p n)
    (∀ b, joint_at r (2^a-1) b target out (fun _ => false) ↔ 2*E-a<b) ∧
    (∀ b v, joint_at r 1 b target out v ↔ 2*E≤b) := by
  intro target out
  exact ⟨fun _ => zero_iff r wide few (target_inj panel) (fresh panel),
    fun _ v => one_cut_iff r wide (target_inj panel) (fresh panel) v⟩

end
end FinalWeave.SourceView
#print axioms FinalWeave.SourceView.upper_one
#print axioms FinalWeave.SourceView.zero_iff
#print axioms FinalWeave.SourceView.one_cut_iff
#print axioms FinalWeave.SourceView.terminal_bit
