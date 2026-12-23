import OwnPhysical
import OwnMeter
import OwnInstant

/-! Fixed language, fixed solver, all qualified own inputs.
The counted time t is now the running time of the *short decider
on the original packet*. No polynomial overhead of an auxiliary
universal solver or a quadratic simulation remains in this variable. -/
namespace CoastlineQ.Own.Physical
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j) (x : Qualified A) {T t : ℕ}
    {d : Cfg 1 (machine A).toTM.Q}

theorem precise (p : (machine A).toTM.reachesIn T (packet A x).cfg d)
    {q : ℕ} (radius : Motion.radius (machine A).toTM (packet A x).cfg T q) (pos : 1≤q) :
    T<2^(packet A x).w ∧ 1≤min q (2^(packet A x).w-1) ∧
      Motion.radius (machine A).toTM (packet A x).cfg T (min q (2^(packet A x).w-1)) := by
  obtain ⟨r,b,f,g,h,_⟩ := nativeQuadraticPacket_rawReplay A 2 x.val x.property
  have l : T≤(packet A x).d := ((machine A).toTM.reachesIn_le_halt p g h).trans b
  have room := Size.spare A x
  refine ⟨by omega,by omega,fun i u => ?_⟩
  obtain ⟨a,c,o⟩ := Motion.natural p (Size.initial A x) u
  obtain ⟨aa,cc,oo⟩ := radius _ u
  exact ⟨le_min aa (a.trans (by omega)),le_min cc (c.trans (by omega)),le_min oo (o.trans (by omega))⟩

/-- A concrete raw certificate for any source path. -/
theorem serialize {cf : Cfg j A.Q} {u p : ℕ} (active : A.qstart≠A.qhalt)
    (repeatable : Motion.Repeats (model A).predict u p)
    (r : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (h : A.halted cf) :
    ∃ C : RawCircuit, C.WellFormed (width (packet A x).w) ∧
      C.encode.length≤(Charge.multiplier (machine A) u p j*Charge.work (length A x+t+1))^2 ∧
      ∀ z∈rows (packet A x), clears (machine A) (packet A x).w (packet A x).d
        (packet A x).cfg (packet A x).state C z := by
  obtain ⟨T,bound,d,path,halt,count,small⟩ := run A x active r h
  let S := Charge.span j (length A x) t
  let w := (packet A x).w
  let R := min S (2^w-1)
  let b := (max T R).size
  obtain ⟨hit,pos,room⟩ := precise A x path small (Charge.pos ..)
  have fits : b≤w := Nat.size_le.mpr (max_lt hit
    (lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos _) (by decide))))
  have low : b≤(Charge.steps j (length A x) t).size :=
    Nat.size_le_size (max_le bound ((min_le_left _ _).trans (Charge.less ..)))
  have time : T<2^b := (le_max_left T R).trans_lt (Nat.lt_size_self _)
  have head : R<2^b := (le_max_right T R).trans_lt (Nat.lt_size_self _)
  have neg := (Own.legal A x).2
  obtain ⟨_,_,g,a,no⟩ := neg.trace
  have n : d.output.cells 1≠Γ.one := by
    rw [Truth.unique path g halt a]
    exact no
  obtain ⟨C,wf,size,pass⟩ := Motion.issue (P:=packet A x) (correct A) repeatable
    path halt n (marked A x) room pos (Size.initial A x) (Size.spare A x)
    neg.stateFits time head fits
  have fee := Charge.bill (machine A) u p (Size.clock A x) low
    (min_le_left S (2^w-1)) count
  exact ⟨C,wf,(RawCircuit.encode_length_le _ _ C rfl wf.2).trans
    ((Coast.Table.mono size).trans fee),pass⟩

theorem lower (active : A.qstart≠A.qhalt) :
    ∃ K : ℕ, ∀ x : Qualified A, ∀ t cf,
      A.reachesIn t (A.initCfg ((family A).packet x)) cf → A.halted cf →
        Size.width (length A x)<K*Charge.work (length A x+t+1) := by
  obtain ⟨u,p,cycle⟩ := Motion.eventual (model A).predict
  refine ⟨Charge.multiplier (machine A) u p j,fun x t cf r h => ?_⟩
  obtain ⟨C,w,b,g⟩ := serialize A x active cycle r h
  apply lt_of_not_ge
  intro small
  exact no_guard A x ⟨C,⟨w,b.trans ((Nat.pow_le_pow_left small 2).trans (Size.square _))⟩,g⟩

end
end CoastlineQ.Own.Physical
#print axioms CoastlineQ.Own.Physical.serialize
#print axioms CoastlineQ.Own.Physical.lower
