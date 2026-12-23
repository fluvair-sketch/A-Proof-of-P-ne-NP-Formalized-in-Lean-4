import KeepPrint
import KeepGeometry

/-! Recover a common challenge time from ANY failure of the
merged table. Reprint either original address order at that same
time, with the two target addresses and all letters fixed. -/
namespace KnotRoundTrip.Next.Shore.Paired
open Complexity Complexity.SAT Complexity.TM
open Coast.Native (decodeTrialBits trialBitLength deadline N wires consistentB_correct)
open Pick (desc arity splice tag date later right timeWord testRow node instant)
open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {n w t i j m : ℕ} {x y z r s c : Bits} {φ ψ : CNF}
  {a : TotalAssignment} {b : Bool} {p q : Space}

def row (n : ℕ) (b : Bool) (x : Bits) :=
  splice (arity n) (shell (arity n) b) x
def readTime (n : ℕ) (r : Bits) := (r.drop 2).take (arity n)
theorem size (h : r.length=Shore.width (Pick.page n)) : 2+arity n≤r.length := by
  rw [h,show Shore.width (Pick.page n)=trialBitLength 2 (arity n) from shape _]
  unfold trialBitLength;omega
theorem written (u : x.length=arity n) (b : Bool) :
    Blend.echo n (Nat.fromBits x) b (row n b x) := by
  have e := issued n b
  have l := size e.1
  exact ⟨(Pick.size_splice l u).trans e.1,stamp l u e.2⟩

theorem echoed (u : x.length=arity n) (l : Nat.fromBits x<deadline (desc n)) (b : Bool) :
    Blend.gate n (row n b x) (Nat.fromBits x) :=
  ⟨_,_,_,(written u b).2,⟨l,fun p => (by decide : (2:ℕ)≠1) (congrArg Fin.val p),
    Pivot.distinct _ _,(consistentB_correct _ _).mpr fun _ _ _ => rfl⟩,rfl,Blend.types n b⟩

theorem separate (u : x.length=arity n) : Function.Injective (fun b => row n b x) := by
  intro d b h
  change row n d x=row n b x at h
  have e := (written u d).2
  rw [h,(written u b).2] at e
  exact Fork.separate (Blend.site n) (Coast.Native.Trial.closure.inj (Option.some.inj e)).2.2.1.symm

theorem normalize (f : φ.Is3CNF) (g : ψ.Is3CNF) (h : r.length=Shore.width (Pick.page (total φ ψ)))
    (q : rawTest (Pick.page (total φ ψ)) (accept φ ψ) r≠[true]) :
    let n := total φ ψ
    let y := readTime n r
    y.length=arity n ∧ ∀ b, rawTest (Pick.page n) (accept φ ψ) (row n b y)≠[true] := by
  have u : (readTime (total φ ψ) r).length=arity (total φ ψ) := by
    have v := size h
    rw [readTime,List.length_take,List.length_drop];omega
  obtain ⟨t,⟨_,_,_,d,v,_⟩,p⟩ := (ordinary f g _).mp q
  have dt : t=Nat.fromBits (readTime (total φ ψ) r) :=
    (Coast.Native.closure_decoded_original_fields _ _ _ _ _ _ d).1
  subst t
  exact ⟨u,fun b => (ordinary f g _).mpr ⟨_,echoed u v.1 b,p⟩⟩
variable {A : Bits → ℕ} {R : Bits → Bits}
theorem read_fp (a : UnaryFn (fun z => arity (A z))) (q : R∈FP) :
    (fun z => readTime (A z) (R z))∈FP :=
  take_mem_FP (drop_mem_FP q (UnaryFn.const 2)) a
theorem row_fp (a : UnaryFn (fun z => arity (A z))) (q : R∈FP) (b : Bool) :
    (fun z => row (A z) b (R z))∈FP := by
  have v := fp a b
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (take_mem_FP v (UnaryFn.const 2)) q)
    (drop_mem_FP v ((UnaryFn.const 2).add a))

end
end KnotRoundTrip.Next.Shore.Paired
