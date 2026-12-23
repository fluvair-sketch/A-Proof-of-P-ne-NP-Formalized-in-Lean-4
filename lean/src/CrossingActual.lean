import CrossingMinimum

/-! From a real source computation to a witness for precisely that original checker. The radius is polynomial in the unexpanded input length, but the final shortest length is proved to exceed its cube. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety
open CoastlineQ.Quant (rows)

theorem native {x : Qualified M} {C : RawCircuit}
    (test : ∀ r∈rows (packet M x), Coast.Native.clears (machine M) (packet M x).w
      (packet M x).d (packet M x).cfg (packet M x).state C r) :
    Full ((family M).packet x) C.encode := by
  have v : (family M).packet x∈Shore.dom := uniformCompactDomain_own M x.val
  refine ⟨v,fun row len => (Shore.applies ..).mpr ⟨v,?_⟩⟩
  change row.length=Shore.width (Shore.page M x.val) at len
  rw [Shore.packet_length,Shore.time_level] at len
  have h := test row len
  change Shore.rawTest (Shore.page M x.val) C.encode row=[true]
  rw [Shore.worker,Shore.time_level]
  exact congrArg (fun b => [b]) h

def ticket (M : TM j) (F : Bits → Bits) (K : ℕ) (z : Bits) :=
  z∉Shore.Q ∧ shortest z (F z) ∧ z.length^3<(F z).length ∧
    ∀ t v, M.reachesIn t (M.initCfg z) v → M.halted v →
      (F z).length≤(K*(z.length+t+1))^2

theorem reinforce (e : Complexity.P=Complexity.NP) (run : M.DecidesInTime Shore.Q T)
    (speed : BigO T (·^a)) :
    ∃ (F : Bits → Bits) (K N : ℕ), F∈FP ∧ 0<K ∧ ∀ x : Qualified M,
      N≤length M x → ticket M F K ((family M).packet x) := by
  obtain ⟨u,v,rep⟩ := Motion.eventual (Physical.model M).predict
  let K := Plain.price M u v
  have pos : 0<K := by unfold K Plain.price Plain.coeff;positivity
  have step := Cylinder.alive M run
  have fp : PolyBound T := BigO.pow_polynomial_bound speed
  have high : PolyBound (fun n => (K*(n+T n+1))^2) :=
    ((PolyBound.const K).mul ((PolyBound.id.add fp).add (PolyBound.const 1))).pow 2
  obtain ⟨q,le⟩ := high
  obtain ⟨F,p,f⟩ := uniform e q
  refine ⟨F,K,u,p,pos,fun x r => ?_⟩
  let z := (family M).packet x
  have proof (t) (c) (s : M.reachesIn t (M.initCfg z) c) (h : M.halted c) :
      ∃ d, Full z d ∧ d.length≤(K*(z.length+t+1))^2 := by
    obtain ⟨C,_,l,u⟩ := Plain.actual M x step rep r s h
    exact ⟨_,native (C:=C) u,l⟩
  obtain ⟨c,t,l,d,m,_⟩ := run z
  obtain ⟨w,h,b⟩ := proof t c d m
  have sz : w.length≤q.eval z.length := by
    apply b.trans
    apply le_trans _ (le z.length)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_left l _) 1)) _
  have g := f z w h sz
  have bad : z∉Shore.Q := Shore.no x.property
  refine ⟨bad,g,lt_of_not_ge (mt (charge g).mpr bad),fun i a p h => ?_⟩
  obtain ⟨_,ok,limit⟩ := proof i a p h
  exact (g.2 _ ok).trans limit

set_option maxHeartbeats 600000 in
theorem all_prefix (e : Complexity.P=Complexity.NP) (run : M.DecidesInTime Shore.Q T)
    (speed : BigO T (·^a)) :
    ∃ (F : Bits → Bits) (K N : ℕ), F∈FP ∧ 0<K ∧ ∀ n≥N,
      Cylinder.overhead M≤n ∧ ∀ z∈Cylinder.block M n,
        z.length=n ∧ ticket M F K z ∧ ∃ x : Qualified M, (family M).packet x=z := by
  obtain ⟨F,K,N,f,p,r⟩ := reinforce e run speed
  obtain ⟨J,u⟩ := Shore.cofinal run speed
  obtain ⟨H,g⟩ := Cylinder.each M J
  refine ⟨F,K,max N H,f,p,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨size,q⟩ := g n b
  refine ⟨size,fun z d => ?_⟩
  have len := (Coast.Native.words_iff _ _).mp ((Cylinder.fraction M n size).1 d)
  obtain ⟨v,l',eq⟩ := q z d
  let x : Qualified M := ⟨v,(u v l').1⟩
  have k : (family M).packet x=z := eq
  have m : length M x=n := (congrArg List.length k).trans len
  refine ⟨len,?_,x,k⟩
  rw [←k]
  exact r x (a.trans_eq m.symm)

end
end KnotRoundTrip.Next.Crossing
