import OwnCubeOriginFibre
import OwnCubeOriginRates

/-! Real programs on the original explicit lists. The eight
retained tests may be specified before selecting the pairs. The
cost is an actual head travel bound measured against the page
length; the enlarged input length is displayed separately. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Bundle (pad stride)
open Feedback.Native (pack chooses widthOK)
open Pairs
variable {p : Bits} {n k K : ℕ} {T V : Finset Bits} {F : Bits → Bits}
    {P : Pairs p n} {M : TM k} {U : ℕ → ℕ}

def ReturnCost (C : Pairs.Cut P T M) (K : ℕ) (S : Finset (Input n)) :=
  ∃ x∈S, ∃ i d l, p.length^7<10*K*d ∧ l<bodyStart n T+(n/2)*Shore.width p ∧
    Pairs.Read M p (P.data x i T) (C.clock x+d) l

structure Pressure (P : Pairs p n) (T V : Finset Bits) (K : ℕ)
    (F : Bits → Bits) (M : TM k) (C : Pairs.Cut P T M) : Prop where
  opening : P.Break F T
  stop : ∀ b, (∃ view : Input n → Fin b → Bool, P.Can T view) ↔ n≤b
  held : ∀ x i, V⊆(P.full x i T).toFinset
  cost : ∀ x i, (pack p (P.full x i T)).length=
    2*p.length+4+(Shore.width p+2)*(n+(T.card-2))
  cross : ∀ x, 2*p.length+3+border p n T≤C.clock x
  later : ∃ S : Finset (Input n), ∃ c, p.length^6≤20*K*(n/2-stride p) ∧
    2^(n/2-stride p)≤S.card ∧ Uniform P F T S c ∧ SameTail S (n/2) ∧
    (Set.InjOn C.record ↑S ∨ (CrossedBack C F S (n/2) ∧ ReturnCost C K S))

theorem pressure (pos : 0<K) (rates : Rates p K n) (core : Core p T) (fixed : V⊆forcedSet p)
    (keep : Preserves P V) (choice : chooses F) (run : M.ComputesInTime F U) :
    ∃ C : Pairs.Cut P T M, Pressure P T V K F M C := by
  obtain ⟨C⟩ := P.make core choice run rates.many
  let i₀ : Fin n := ⟨0,by have := rates.many;omega⟩
  have less : n/2≤n := Nat.div_le_self ..
  refine ⟨C,⟨P.split core choice (rates.fee.trans_le less),P.bits_iff core,
    keep.through core fixed,?_,fun x => (C.crossing x i₀ run).1,?_⟩⟩
  · intro x i
    rw [Inspect.size (P.facet x i core).typed,P.full_size x i core]
    rfl
  obtain ⟨S,c,size,group,tail,alternate⟩ := C.two_ways core choice run rates.fee.le less
  refine ⟨S,c,rates.states,size,group,tail,alternate.imp_right fun back => ⟨back,?_⟩⟩
  obtain ⟨x,m,i,d,l,late,early,read⟩ := CrossedBack.price C back less
  exact ⟨x,m,i,d,l,rates.travel.trans_lt (Nat.mul_lt_mul_of_pos_left late (by positivity)),early,read⟩

def PublicCut (p : Bits) (T V : Finset Bits) (K : ℕ) :=
  ∃ P : Pairs p (dimension p), Preserves P V ∧
    ∀ {k : ℕ} {M : TM k} {F : Bits → Bits} {U : ℕ → ℕ},
      chooses F → M.ComputesInTime F U →
        ∃ C : Pairs.Cut P T M, Pressure P T V K F M C

theorem public_cut (pos : 0<K) (rates : Rates p K (dimension p)) (core : Core p T)
    (fixed : V⊆forcedSet p) (eight : V.card≤8) :
    PublicCut p T V K := by
  obtain ⟨A,keep⟩ := reserve_eight rates fixed eight
  exact ⟨A,keep,fun pick run => pressure pos rates core fixed keep pick run⟩

theorem active {j : ℕ} (A : TM j) (nonhalt : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
      let p := Shore.page A x.val
      p.length^6≤K*(forcedSet p).card ∧ Rates p K (dimension p) ∧
      ∀ T, Core p T → ∀ V⊆forcedSet p, V.card≤8 → PublicCut p T V K := by
  obtain ⟨K,N,pos,high⟩ := sixth A nonhalt
  refine ⟨K,max N (64*K),pos,fun x big => ?_⟩
  obtain ⟨_,_,_,_,size⟩ := high x (max_le_iff.mp big).1
  have valid : Shore.page A x.val∈Shore.dom := NativeSafety.uniformCompactDomain_own A _
  have r := rate_at valid pos (max_le_iff.mp big).2 size
  exact ⟨size,r,fun _ core _ fixed eight => public_cut pos r core fixed eight⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.pressure
#print axioms CoastlineQ.Own.Cube.OriginCut.public_cut
#print axioms CoastlineQ.Own.Cube.OriginCut.active
