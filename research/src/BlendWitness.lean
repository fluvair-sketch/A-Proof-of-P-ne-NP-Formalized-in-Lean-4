import BlendCases

/-! At every legal time there are two distinct original KEEP rows
with the two orders, the same author state, and an actual transfer
to halt writing ONE to the first output cell. -/
namespace KnotRoundTrip.Next.Shore.Blend
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant (Packet)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Pick (desc page arity)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF} {C : RawCircuit}

variable {Y : Policy} {q : Meta (desc n).toTM.Q} {a : Addr} {v : Old}

def site (n : ℕ) : Meta (desc n).toTM.Q := ⟨⟨2,by change 2<2^1+1;decide⟩,1,1,1⟩
def ink : Old := fun _ => Γ.one
def two (n : ℕ) (b : Bool) := Pivot.targets (site n) b
def echo (n t : ℕ) (b : Bool) (r : Bits) :=
  r.length=Shore.width (Pick.page n) ∧
    Pick.unpack n r=some (.closure t (site n) (two n b) ink)

theorem close (n : ℕ) :
    (Staged.after (pack n) (site n) ink).state=(desc n).toTM.qhalt ∧
    ∀ b, dangerB (two n b) (Staged.contents (pack n) (site n) (two n b) ink)=true := by
  refine ⟨Fin.ext (goes (q:=site n) rfl ink),fun b => ?_⟩
  have h : nextCell (desc n).toTM (checkpoint (desc n)).input.cells (site n)
      .one .one (.out 1) .one=Γ.one := by
    rw [nextCell,ite_eq_left (show (site n).outHead≠0 ∧ 1=(site n).outHead from
      ⟨show (1:ℕ)≠0 by decide,rfl⟩)]
    exact congrArg Γw.toΓ (halt n _ .one .one (site n).state rfl).2
  apply (dangerB_correct _ _).mpr
  cases b
  · exact ⟨1,rfl,h⟩
  exact ⟨0,rfl,h⟩

theorem types (n : ℕ) (b : Bool) : mixed (site n) (two n b) := by
  intro i j _ neq
  have h (k) := Pivot.describes (m:=site n) rfl ink b k
  rcases h i with ⟨x,_⟩|⟨x,_⟩ <;> rcases h j with ⟨y,_⟩|⟨y,_⟩ <;>
    change extendAddr (site n) (Pivot.targets (site n) b) i≠
      extendAddr (site n) (Pivot.targets (site n) b) j at neq <;>
    unfold two <;> rw [x,y] <;> first | exact (neq (x.trans y.symm)).elim | simp [lane]

theorem two_rows (n : ℕ) (e : t<deadline (desc n)) :
    ∃ f : Bool → Bits, Function.Injective f ∧ ∀ b, echo n t b (f b) ∧ gate n (f b) t := by
  have code : Stop.Codec (pack n) := by
    refine ⟨?_,fun q => ?_⟩
    · change 1<arity n
      have := Pick.room n;omega
    change nativeTrialDecodeState (desc n) q.val=_
    unfold nativeTrialDecodeState
    split
    · rfl
    exact False.elim (by rename_i h;exact h q.isLt)
  have l : t<2^arity n := e.trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold arity wires;omega))
  have g : 1<2^arity n := Nat.one_lt_two_pow (by have := Pick.room n;omega)
  have a : NativeFits (arity n) t (site n) (heads (site n)) := by
    refine ⟨l,g,g,g,fun i => ?_⟩
    fin_cases i <;> exact Nat.le_sub_one_of_lt g
  have for_each (b : Bool) : ∃ r, echo n t b r ∧ gate n r t := by
    obtain ⟨r,k,d⟩ := Fork.prints code (Fork.bound (P:=pack n) a rfl b) ink
    have z : r.length=Shore.width (Pick.page n) :=
      (show r.length=trialBitLength 2 (arity n) from k).trans (shape (desc n)).symm
    have v : Staged.active (pack n) t (site n) (two n b) ink :=
      ⟨e,fun f => (by decide : (2:ℕ)≠1) (congrArg Fin.val f),
        Pivot.distinct _ _,(consistentB_correct _ _).mpr (fun _ _ _ => rfl)⟩
    exact ⟨r,⟨z,d⟩,_,_,_,d,v,rfl,types n b⟩
  choose f p using for_each
  refine ⟨f,fun i j h => ?_,p⟩
  have d := (p i).1.2
  rw [h,(p j).1.2] at d
  exact Fork.separate (site n) (Trial.closure.inj (Option.some.inj d)).2.2.1.symm

theorem good (u : models n Y C) :
    Pick.honest n C.encode ↔ ∀ t<deadline (desc n), ¬(Y false t ∧ Y true t) := by
  constructor
  · intro q t e h
    obtain ⟨f,_,g⟩ := two_rows n e
    exact (iff_both u _).mpr ⟨t,(g false).2,h⟩ ((applies _ _ _).mp
      (q _ (g false).1.1)).2
  intro q r _
  apply (applies _ _ _).mpr
  refine ⟨valid_packet _,Classical.byContradiction ?_⟩
  intro e
  obtain ⟨t,⟨_,_,_,_,a,_⟩,p⟩ := (iff_both u _).mp e
  exact q t a.1 p

end
end KnotRoundTrip.Next.Shore.Blend
