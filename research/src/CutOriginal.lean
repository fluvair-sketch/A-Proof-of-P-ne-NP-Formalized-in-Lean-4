import CutDelayed

/-! Instantiate with the real negative compiler packet. A valid
challenge may name arbitrarily distant target slots, on either
physical tape. Both cells are proved correct for every true cut. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

variable {F : Verdict.Rule P.D.toTM}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc uniformCompactDomain_own)
open Verdict (pack rule)
variable {D : TM k} {pad : ℕ} {S : Finset Bits}

theorem blank (y : Bits) (i : ℕ) (l : y.length+1≤ i) :
    (Tape.init (y.map Γ.ofBool)).cells i=Γ.blank := by
  cases i with
  | zero => omega
  | succ i => exact Tape.init_ofBool_cells_ge y i (by omega)
theorem limited (D : TM k) (pad : ℕ) :
    Limited (pack D pad) ((page D pad).length+1) := by
  refine ⟨Slim.radius _ _,?_⟩
  let x := encodeDesc (fixedNativeDesc D)
  let y := total D pad
  have e : (page D pad).length=2*x.length+2+y.length := pair_length x y
  intro b v
  cases b with
  | work i =>
    change (page D pad).length+1≤ i at v
    change (Tape.init (y.map Γ.ofBool)).cells i=Γ.blank
    exact blank y i (by omega)
  | out i =>
    change (page D pad).length+1≤ i at v
    exact blank (page D pad) i v
theorem window_ok (r : real D pad) (g : ready (fixedNativeDesc D) (page D pad).length H) :
    Windows (pack D pad) (page D pad).length H :=
  ⟨time_level _ _,limited _ _,negative r,Verdict.codec r,g⟩
theorem worker (D : TM k) (pad : ℕ) (C : RawCircuit) (r : Bits) :
    rawTest (page D pad) C.encode r=[true] ↔
      let P := pack D pad
      clears P.D P.w P.d P.cfg P.state C r := by
  rw [Shore.worker,List.cons.injEq]
  exact and_iff_left rfl

theorem find_no (s : ¬Shore.fits (page D pad) S)
    (b : within (pack D pad).w (page D pad).length C) :
    ∃ r∈S, ¬clears (pack D pad).D (pack D pad).w (pack D pad).d
      (pack D pad).cfg (pack D pad).state C r := by
  by_contra! u
  exact s ⟨C.encode,b.2,fun r k => (worker _ _ _ _).mpr (u _ k)⟩

def contains (P : Packet) (F : Verdict.Rule P.D.toTM) (H : ℕ) (S : Finset Bits) :=
  ∃ z∈S, ghost P F H z ∧
    ∃ f : Fin (H+1) → Bits, Function.Injective f ∧
      ∀ i, f i∈S ∧ f i≠z ∧ realRow P i.val (f i)
theorem forced (w : Windows (pack D pad) (page D pad).length H)
    (s : ¬Shore.fits (page D pad) S)
    (r : ∀ i∈S, i.length=Shore.width (page D pad)) :
    contains (pack D pad) (rule D) H S := by
  obtain ⟨C,c,u⟩ := dark_code w (author D) (Verdict.enter D pad)
  obtain ⟨z,a,e⟩ := find_no s c
  have b := u z ((r _ a).trans (packet_length D pad)) e
  have cover (i : Fin (H+1)) : ∃ y∈S, realRow (pack D pad) i.val y := by
    obtain ⟨G,g,d⟩ := live_code w (Nat.le_of_lt_succ i.isLt)
    obtain ⟨y,m,h⟩ := find_no s g
    exact ⟨y,m,(d y).mp h⟩
  choose f l v using cover
  refine ⟨z,a,b,f,fun i j y => Fin.ext (exclusive (v i) (by rw [y];exact v j)),?_⟩
  exact fun i => ⟨l i,fun h => separated (h ▸ v i : realRow _ i.val z) b,v i⟩

theorem complete (v : contains P F H S) :
    H+2≤S.card ∧ ∀ j≤H, P.D.toTM.reachesIn j P.cfg (frame P j) ∧
      P.D.toTM.step (frame P j)=some (frame P (j+1)) := by
  obtain ⟨z,u,_,f,m,l⟩ := v
  constructor
  · let g : Option (Fin (H+1)) → ↥S := fun i => match i with
      | none => ⟨z,u⟩
      | some j => ⟨f j,(l j).1⟩
    have k : Function.Injective g := by
      intro i j e
      have r := congrArg Subtype.val e
      cases i <;> cases j
      · rfl
      · exact False.elim ((l _).2.1 r.symm)
      · exact False.elim ((l _).2.1 r)
      exact congrArg some (m r)
    have l : H+1<S.card := by simpa using Fintype.card_le_of_injective g k
    exact l
  intro j h
  obtain ⟨_,_,_,_,t,p⟩ := (l ⟨j,Nat.lt_succ_of_le h⟩).2.2
  exact hit p t.2.1

end
end KnotRoundTrip.Next.Shore.Cut
