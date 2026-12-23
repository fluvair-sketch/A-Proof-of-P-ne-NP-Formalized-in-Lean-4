import OriginPlug
import OriginRate

/-! Use eight instances of one arbitrary DAG, six ORs and one AND, with two sets of three input gates and a final output gate. A full fitted two-cell reader therefore costs at most 8g+14 gates. The real machine may be queried after halting. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open Bus (Inputs Reading Has More Calc)
variable {C : RawCircuit} {j n b : ℕ} {M : TM j} {x : Qualified M}

theorem cast_bool (p : Prop) : @decide p (Classical.propDecidable p) = true ↔ p :=
  @decide_eq_true_iff p (Classical.propDecidable p)

theorem side (wf : C.WellFormed (width P.w)) (read : anchorExact P b C) (i : Fin 2) :
    Calc (Board P.D P.w) [] (4*C.length+6) (fun x => ∃ l, seen P b i l x) := by
  obtain ⟨D,d,p⟩ := install (D:=P.D) (w:=P.w) i
  have armG (l) : Calc (Board P.D P.w) D C.length (seen P b i l) :=
    (evaluate wf (p b l)).adjust le_rfl (fun x => read x i l)
  have each := ((armG .zero).or (armG .one)).or ((armG .blank).or (armG .start))
  have sum : Calc (Board P.D P.w) D (4*C.length+3) (fun x => ∃ l, seen P b i l x) := by
    apply each.adjust (by omega)
    intro u
    constructor
    · rintro ((q|q)|(q|q)) <;> exact ⟨_,q⟩
    rintro ⟨l,h⟩
    cases l <;> tauto
  obtain ⟨R,r,y⟩ := sum.make d.top
  have s := d.trans r
  intro V k m
  -- Re-embed the complete subcircuit on the original queries after any previous gates.
  have wt := origin m.top
  obtain ⟨Y,v,old⟩ := simulate r.top m.top wt
  obtain ⟨u,a,h⟩ := y
  have z := old u a
  refine ⟨_,v.le (by have := s.fee; simp only [List.length_nil] at this; omega),z.change ?_⟩
  intro q
  rw [pin_value (h q)]
  exact cast_bool _

theorem reader (wf : C.WellFormed (width P.w)) (read : anchorExact P b C) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧ G.length≤8*C.length+14 ∧
      ∀ x : Reading P.D P.w,
        Binary.observe G ((Board P.D P.w).bits x)=true ↔ atPair P x := by
  have both := (side wf read 0).and (side wf read 1)
  obtain ⟨Z,z,g⟩ := both.make (Bus.initial _)
  obtain ⟨G,f,c,v⟩ := Bus.output z.top g
  have k := z.fee
  simp only [List.length_nil] at k
  refine ⟨G,f,by omega,fun y => ?_⟩
  rw [Binary.observe,v y,Option.getD_some]
  exact (cast_bool _).trans (common P b y).symm

theorem reconstruct (wf : C.WellFormed (width (packet M x).w))
    (s : anchorExact (packet M x) b C) :
    ∃ G : RawCircuit, G.WellFormed (width (packet M x).w) ∧ G.length≤8*C.length+14 ∧
      TracePrice.Exact M x G := by
  obtain ⟨G,f,l,e⟩ := reader wf s
  exact ⟨G,f,l,fun t m a v d => e ⟨t,m,a,v,d⟩⟩

theorem per_anchor {B : ℕ} (held : Lock M x t B) (y : 0<length M x)
    (a : b<2^(packet M x).w) (wf : C.WellFormed (width (packet M x).w)) :
    B < 128*(size (length M x) C (badAt (packet M x) b C).card)^2 := by
  obtain ⟨R,w,k,r⟩ := correct_star (Own.legal M x).1.fit a wf
  obtain ⟨G,f,c,s⟩ := reconstruct w r
  let n := length M x
  let e := (badAt (packet M x) b C).card
  have clock := Size.clock M x
  have u : 6*width (packet M x).w+5≤256*n := by unfold n width;omega
  have p := Nat.mul_le_mul_right e u
  have q : width (packet M x).w+G.length+2≤8*(size n C e) := by
    unfold size
    rw [Nat.mul_add (256*n) e 1,Nat.mul_one]
    change R.length≤fixCost (width (packet M x).w) (baseCost C) e at k
    unfold fixCost at k
    have l : width (packet M x).w≤41*n := by unfold width n;omega
    change 0<n at y
    omega
  apply lt_of_lt_of_le (TracePrice.pays held s)
  apply (RawCircuit.encode_length_le _ _ G rfl f.2).trans
  have l := Nat.pow_le_pow_left q 2
  rw [mul_pow] at l
  change _ ≤128*(size n C e)^2
  nlinarith

end
end CoastlineQ.Own.Origin
