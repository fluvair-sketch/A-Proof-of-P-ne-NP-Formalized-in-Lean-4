import CrossingSplit
import CrossingActual

/-! The manuscript's horizontal intersection, on the genuine unexpanded owner packets. One constant time works for every free suffix. At that time the real machine has eliminated all equally long yes rivals, yet all owner completions remain visible. It must still read the end marker and pay the source clock lower bound. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits

def horizontal (M : TM j) (x : Bits) (B K : ℕ) :=
  header M <+: x ∧ x∉Shore.Q ∧
  arrival M x ((header M).length+1) B ∧
  (∀ y : Bits, y.length=x.length → samePast M x y B → y∉Shore.Q) ∧
  (∀ t≥B, ¬rival M x t) ∧
  (∀ t, M.halted (run M x t) → Size.width x.length<K*t ∧ x.length+1<t)

theorem eclipse (d : M.DecidesInTime Shore.Q T) (speed : BigO T (·^a)) :
    ∃ B K H, 0<K ∧ ∀ s : Bits, H≤s.length →
      let x := Cylinder.code M s
      horizontal M x B K ∧ samePast M (header M) x B ∧
      history M x B=Cylinder.block M x.length ∧
      (history M x B).card=2^s.length := by
  obtain ⟨B,h⟩ := uniform_block d
  obtain ⟨N,p⟩ := own d speed
  obtain ⟨K,J,l,u⟩ := late d
  refine ⟨B,K,max N J,l,fun s f => ?_⟩
  let x := Cylinder.code M s
  obtain ⟨k,b,e,c⟩ := h s
  have n : N≤x.length := by rw [show x=Cylinder.code M s by rfl,Cylinder.size];omega
  have r : header M <+: x := ⟨s++[true],rfl⟩
  have lock (y : Bits) (m : y.length=x.length) (q : samePast M x y B) : y∉Shore.Q :=
    p _ ((exactly_past b r m).mp q) (n.trans_eq m.symm)
  refine ⟨⟨r,p _ r n,b,lock,?_,fun t g => ⟨u s (by omega) t g,lower r d g⟩⟩,k,e,c⟩
  rintro t a ⟨y,⟨_,size,miss⟩,joint⟩
  exact miss (iff_of_false (p _ r n) (lock y size (before M joint.1 a)))

structure Point (M : TM j) (F : Bits → Bits) (B K C : ℕ) (x : Bits) : Prop where
  horizontal : Crossing.horizontal M x B K
  fromStart : samePast M (header M) x B
  allAlive : history M x B=Cylinder.block M x.length
  volume : (history M x B).card=2^(x.length-Cylinder.overhead M)
  vertical : ticket M F C x
  actual : ∃ u : Qualified M, (family M).packet u=x

set_option maxHeartbeats 800000 in
theorem black (collapse : Complexity.P=Complexity.NP) (d : M.DecidesInTime Shore.Q T)
    (speed : BigO T (·^a)) :
    ∃ (F : Bits → Bits) (B K C N : ℕ), F∈FP ∧ 0<K ∧ 0<C ∧
      ∀ n≥N, Cylinder.overhead M≤n ∧ ∀ x∈Cylinder.block M n,
        x.length=n ∧ Point M F B K C x := by
  obtain ⟨F,C,V,fp,pos,g⟩ := all_prefix collapse d speed
  obtain ⟨B,K,H,u,h⟩ := eclipse d speed
  refine ⟨F,B,K,C,V+Cylinder.overhead M+H,fp,u,pos,fun n l => ?_⟩
  obtain ⟨size,e⟩ := g n (by omega)
  refine ⟨size,fun x t => ?_⟩
  obtain ⟨m,a,v⟩ := e x t
  obtain ⟨s,w,rfl⟩ := Finset.mem_image.mp t
  have eq := (Coast.Native.words_iff ..).mp w
  obtain ⟨p,d,f,r⟩ := h s (by omega)
  exact ⟨m,⟨p,d,f,by rw [m,←eq];exact r,a,v⟩⟩

theorem fixed_machine (collapse : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (M : TM j) (F : Bits → Bits) (B K C N : ℕ),
      fast M ∧ F∈FP ∧ 0<K ∧ 0<C ∧
      ∀ n≥N, Cylinder.overhead M≤n ∧ ∀ x∈Cylinder.block M n,
        x.length=n ∧ Point M F B K C x := by
  have small : Shore.Q∈Complexity.P := by
    rw [←BarrierRoundTrip.collapse_levels collapse 2]
    exact Shore.in_level
  obtain ⟨a,j,M,T,d,speed⟩ := Set.mem_iUnion.mp small
  obtain ⟨F,B,K,C,N,q⟩ := black collapse d speed
  exact ⟨j,M,F,B,K,C,N,⟨a,T,d,speed⟩,q⟩

end
end KnotRoundTrip.Next.Crossing
