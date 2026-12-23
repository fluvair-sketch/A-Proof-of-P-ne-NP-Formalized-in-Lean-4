import SpotBoard

/-! A public section and projection for the actual variable-length
witness words, not only for total valuations. Both run in FP even
when P and NP are treated as unrelated. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex trim zero)
open TapeCuts (skip)
open scoped Classical
noncomputable section

def liftWord (z w : W) := List.replicate (cut z) false ++ w
def forget (z w : W) := (w.drop (cut z)).take (n z)
def produce (t : W) := liftWord (pairFst t) (pairSnd t)
def recover (t : W) := forget (pairFst t) (pairSnd t)

theorem produce_fp : produce∈FP :=
  Cobham.appendFn_mem_FP (cost_index.lift.replicate_mem_FP false) pairSnd_mem_FP
theorem recover_fp : recover∈FP :=
  take_mem_FP (drop_mem_FP pairSnd_mem_FP cost_index.lift) cost_width.lift

theorem grow (φ : CNF) (r : ℕ) : φ.encode.length≤(φ.mapVar (·+r)).encode.length := by
  have each (u : Clause) : u.encode.length≤(u.mapVar (·+r)).encode.length := by
    induction u with
    | nil => exact le_rfl
    | cons l u ih =>
      change _≤(Clause.encode (l.mapVar (·+r)::Clause.mapVar (·+r) u)).length
      rw [Clause.encode_cons,Clause.encode_cons]
      simp only [List.length_append,Lit.encodeRaw_length,doubleBits_length,Lit.mapVar]
      omega
  induction φ with
  | nil => exact le_rfl
  | cons l t ih =>
    have h := each l
    rw [CNF.mapVar_cons,CNF.encode_cons,CNF.encode_cons]
    simp only [List.length_append];omega

theorem room (s : Bool) (z : W) : cut z+n z≤width (form s z) := by
  have a := grow (NameSwap.pivot (data z)) 2
  have b := grow (expand z) (cut z)
  have c : (NameSwap.head s).encode.length=60 := by cases s <;> rfl
  have e : cut z=(NameSwap.pivot (data z)).encode.length+3 := by
    rw [cut,NameSwap.off,(NameSwap.pivot_spec (data z)).1]
  change cut z + (expand z).encode.length + 1 ≤ _
  simp only [width,form,main,NameSwap.body,CNF.encode_append,List.length_append,c]
  unfold cut at *
  omega

theorem prepended (z w : W) :
    Assignment.get (liftWord z w)=write z (Assignment.get w) := by
  funext i
  by_cases p : i<cut z
  · have q : i<(List.replicate (cut z) false).length := by simpa only [List.length_replicate] using p
    simp [liftWord,write,p,Assignment.get,List.getElem?_append_left q]
  have q : (List.replicate (cut z) false).length ≤ i := by
    rw [List.length_replicate];exact le_of_not_gt p
  simp only [liftWord,write,ite_eq_right p,Assignment.get,List.getElem?_append_right q,
    List.length_replicate]

theorem removed (z w : W) :
    Assignment.get (forget z w)=project z (Assignment.get w) := by
  funext i
  by_cases p : i<n z
  · rw [visible z _ i p,forget]
    simp [Assignment.get,p,Nat.add_comm]
  rw [forget,Assignment.get_of_length_le ((List.length_take_le _ _).trans (le_of_not_gt p)),
    project,trim,ite_eq_right p]

theorem goes (s : Bool) {z w : W} (p : ThreeSAT.Witness (rightBoard z) w) :
    ThreeSAT.Witness (emit s z) (liftWord z w) ∧ forget z (liftWord z w)=w := by
  obtain ⟨φ,e,l,t⟩ := p.1
  have r : expand z=φ := CNF.encode_injective e
  subst φ
  have bound : w.length≤n z := l
  refine ⟨⟨⟨_,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (shape _ _)⟩,?_⟩
  · rw [liftWord,List.length_append,List.length_replicate]
    exact (Nat.add_le_add_left bound _).trans (room s z)
  · rw [←CNF.evalTotal_get_internal,prepended,crossed]
    exact t
  rw [forget,liftWord,List.drop_append_of_le_length (by rw [List.length_replicate])]
  simp [List.take_of_length_le bound]

theorem back (s : Bool) {z w : W} (p : ThreeSAT.Witness (emit s z) w) :
    ThreeSAT.Witness (rightBoard z) (forget z w) := by
  obtain ⟨φ,e,_,t⟩ := p.1
  have r : form s z=φ := CNF.encode_injective e
  subst φ
  have h := ((NameSwap.evaluated _ _ _ _).mp
    ((semantics s z (Assignment.get w)).mp t).1).2.2
  refine ⟨⟨_,rfl,List.length_take_le _ _,?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (valid _)⟩
  rw [←CNF.evalTotal_get_internal,removed]
  exact (Chambers.full h).2

end
end KnotRoundTrip.Next.Spot
