import ForkForbid

/-! Exact projection of the *full* unbudgeted raw-code language
onto every active positive-author pair at once. The truth table
construction is charged, and is not asserted to have cubic cost. -/
namespace KnotRoundTrip.Next.Shore.Fork
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Verdict (pack rule)
open Pivot (targets olds)
open scoped Classical
noncomputable section
variable {k pad j t n : ℕ} {D : TM k} {P : Packet} {r c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
  {F : Verdict.Rule P.D.toTM} {u : Ink} {A : BoolInv 2 P.D.toTM.Q}
variable {R : Paint} {w o : Γ} {b : Bool} {i : Key}

def cost (P : Packet) := Coast.Table.charge (Coast.Native.width P.w)
    ((Coast.Native.words (Coast.Native.width P.w)).card+1)
def available (P : Packet) (R : Paint) := ∀ i, active P i → R i false → ¬R i true
def observes (P : Packet) (F : Verdict.Rule P.D.toTM) (C : RawCircuit) (R : Paint) :=
  ∀ i, active P i → ∀ b, yes P F C i b ↔ R i b

theorem realization (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (codec : Stop.Codec P) (base : Cut.Limited P n) (h : available P R) :
    ∃ C : RawCircuit, Clip.solves P C ∧ C.encode.length≤cost P ∧ observes P F C R := by
  let W : Paint := fun i b => active P i ∧ R i b
  have l : compatible W := fun i x y => h i x.1 x.2 y.2
  obtain ⟨C,g,d,k⟩ := realize codec F W
  refine ⟨C,⟨g,licensed neg au base k l⟩,d,fun i a b => ?_⟩
  have p := target (w:=i.work) (o:=i.out) neg au k (m:=head F i) ⟨rfl,rfl⟩
    (fits neg F a b)
  change yes P F C i b ↔ active P i ∧ R i b at p
  exact p.trans (and_iff_right a)

theorem exact (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (codec : Stop.Codec P) (base : Cut.Limited P n) :
    (∃ C, complete P C ∧ observes P F C R) ↔ available P R := by
  constructor
  · rintro ⟨C,q,g⟩ i a x y
    exact clash neg au codec q a ((g i a false).mpr x) ((g i a true).mpr y)
  intro h
  obtain ⟨C,f,_,w⟩ := realization neg au codec base h
  exact ⟨C,fun r _ => f.2 r,w⟩

theorem checked (D : TM k) (pad : ℕ) (C : RawCircuit) :
    complete (pack D pad) C ↔ ∀ r : Bits, r.length=Shore.width (page D pad) →
        rawTest (page D pad) C.encode r=[true] := by
  constructor
  · intro v r l
    exact (Cut.worker _ _ _ _).mpr (v r (l.trans (packet_length D pad)))
  intro u r l
  have g : r.length=Shore.width (page D pad) :=
    (show r.length=trialBitLength 2 (pack D pad).w from l).trans (packet_length _ _).symm
  exact (Cut.worker _ _ _ _).mp (u r g)

theorem over (h : real D pad) (q : complete (pack D pad) C) :
    (page D pad).length^3<C.encode.length := by
  have v : page D pad∈dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own _ _
  obtain ⟨U,l⟩ := Shore.universal (Shore.width (page D pad))
  exact lt_of_not_ge fun b => no_joint v (no h) l ⟨C.encode,b,
    fun r e => (checked D pad C).mp q r ((l r).mp e)⟩

theorem original (h : real D pad) (R : Paint) :
    available (pack D pad) R ↔ ∃ C : RawCircuit,
      C.WellFormed (Coast.Native.width (pack D pad).w) ∧
      (page D pad).length^3<C.encode.length ∧ C.encode.length≤cost (pack D pad) ∧
      (∀ r : Bits, r.length=Shore.width (page D pad) → rawTest (page D pad) C.encode r=[true]) ∧
      observes (pack D pad) (rule D) C R := by
  have neg : Negative (pack D pad).D (pack D pad).w (pack D pad).d (pack D pad).cfg := negative h
  have j := Verdict.codec h
  have k := Cut.limited D pad
  constructor
  · intro p
    obtain ⟨C,u,b,f⟩ := realization neg (Cut.author D) j k p
    have q : complete (pack D pad) C := fun r _ => u.2 r
    exact ⟨C,u.1,over h q,b,(checked D pad C).mp q,f⟩
  rintro ⟨C,_,_,_,q,v⟩
  exact (exact neg (Cut.author D) j k).mp ⟨C,(checked D pad C).mpr q,v⟩

end
end KnotRoundTrip.Next.Shore.Fork
