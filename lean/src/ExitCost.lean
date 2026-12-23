import ExitAddress

/-! Fixed machine: the control predicate costs linear formula size
and quadratic serialized bits, with gate references paid in full. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

open Coast.Native
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant (Packet rows yes reader value)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (Loc Old prior heads_available prior_at)
variable {P : Packet} {F : Rule P.D.toTM} {r : Bits}

open BoolFormula (var tru fls conj disj neg)
open Coast.Table (atBit)
variable {D : TMDesc} {m : Meta D.toTM.Q} {a : Addr} {v : Ink}

def scale (D : TMDesc) := 64+6*Fintype.card D.toTM.Q
def coeff (D : TMDesc) := 2+scale D*6*(100+2*(scale D*6))
def probe (P : Packet) (F : Rule P.D.toTM) :=
  (inputOk P F).compileRaw (Coast.Native.width P.w)

theorem vars (P : Packet) (F : Rule P.D.toTM) :
    ∀ j ∈ (inputOk P F).vars, j<Coast.Native.width P.w := by
  intro j u
  simp only [inputOk,BoolFormula.vars,Finset.mem_union,pairOk,belongs] at u
  rcases u with ((v|(v|v))|((v|v)|(v|v)))
  all_goals
    first
    | exact shape _ _ _ _ v
    | have a := word_shape v
      simp only [Nat.length_toBits,val_size] at a
      unfold Coast.Native.width
      omega

theorem state_cost (D : TMDesc) (s : D.toTM.Q → Prop) (w : ℕ) :
    (testStates D w (states D s)).size≤1+(3*w+2)*Fintype.card D.toTM.Q := by
  refine (testCost D w _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  rw [states,Finset.length_toList]
  exact Finset.card_le_univ _

theorem size_bound (P : Packet) (F : Rule P.D.toTM) :
    (inputOk P F).size≤scale P.D*(P.w+1) := by
  have a := state_cost P.D F.valid P.w
  have b := state_cost P.D F.armed P.w
  have c := word_cost (4*P.w) (Nat.toBits P.w 1)
  have d := word_cost (5*P.w+1) (Nat.toBits P.w 0)
  have e := word_cost (6*P.w+2) (Nat.toBits P.w 0)
  have f := word_cost (7*P.w+2) (initialValueBits Γ.start)
  have g := word_cost (7*P.w+4) (initialValueBits Γ.start)
  simp only [Nat.length_toBits,val_size] at c d e f g
  simp only [inputOk,pairOk,belongs,BoolFormula.size,scale]
  nlinarith

theorem estimate (clock : w=2*n+3) (l : 0<n) :
    Coast.Table.price (Coast.Native.width w) (scale D*(w+1))≤coeff D*n^2 := by
  have a : scale D*(w+1)≤scale D*6*n := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  apply (Coast.Table.mono a).trans
  have v : (Coast.Native.width w)≤41*n := by unfold Coast.Native.width;omega
  let u := scale D*6
  change Coast.Table.price _ (u*n)≤(2+u*(100+2*u))*n^2
  have h : 2*(Coast.Native.width w+u*n)+5≤(90+2*u)*n := by
    rw [Nat.add_mul,Nat.mul_assoc 2 u n];omega
  calc
    _ ≤ u*n+1+u*n*((90+2*u)*n) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left u (show n≤n^2 by nlinarith),
      show 1≤n^2 by nlinarith]

theorem cheap (clock : P.w=2*n+3) (l : 0<n) (c : Stop.Codec P)
    (F : Rule P.D.toTM) :
    (probe P F).WellFormed (Coast.Native.width P.w) ∧
    (probe P F).encode.length≤coeff P.D*n^2 ∧
    implements P F (Raw.labels (Coast.Native.width P.w) (probe P F)) := by
  let W := Coast.Native.width P.w
  let G := inputOk P F
  let C := probe P F
  have pos : 0<W := by unfold W Coast.Native.width;omega
  have tmp (Y : Finset Bits) : Coast.Table.fits W Y (fun x => G.eval (atBit x)) G :=
    ⟨vars P F,fun _ _ => rfl⟩
  obtain ⟨u,v,_⟩ := Coast.Table.compiled pos _ (tmp ∅)
  refine ⟨u,v.trans ((Coast.Table.mono (size_bound _ _)).trans (estimate clock l)),?_⟩
  intro t m a v
  let x := query P.D P.w t m a v
  have l : x.length=W := fixed m a v
  have z : C.eval? x=some (G.eval (atBit x)) :=
    (Coast.Table.compiled pos _ (tmp {x})).2.2 x (Finset.mem_singleton_self _) l
  change CoastlineQ.Quant.value id (Raw.labels W C) x=true ↔ _
  rw [Raw.observe l,Binary.observe,z]
  exact meets c F t m a v

end
end KnotRoundTrip.Next.Shore.Verdict
