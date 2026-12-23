import OwnCubeOriginPull

/-! The physical prefix charge in OwnSliceBilling.prepare with
room for any additional 40(w+1) gates. This covers both the
static address mask and the two-stage mask. In both cases it is
the whole serialized circuit that must fit the original N³. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Slice
variable {j t r u p : ℕ} (A : TM j) (x : Qualified A)

def rate (u p : ℕ) := Plain.coeff (Plain.scaleCost (machine A) u p+40) j

theorem rate_bound (u p : ℕ) : 0<rate A u p ∧ Plain.price A u p≤rate A u p := by
  unfold rate Plain.price Plain.coeff
  exact ⟨by positivity,Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)⟩

def Paid (r : ℕ) :=
  ∃ R f C, EndAt A x r R f C ∧ ∀ G : RawCircuit,
    G.WellFormed (width (packet A x).w) → G.length≤C.length+40*((packet A x).w+1) →
    Slice.original A x G

theorem charge {cf : Cfg j A.Q} (rep : Motion.Repeats (Physical.model A).predict u p)
    (start : u≤length A x) (run : A.reachesIn t (A.initCfg ((family A).packet x)) cf)
    (pos : 0<t) (money : (rate A u p*(length A x+t+1))^2≤(length A x)^3)
    (le : r≤stopAt A x t) : Paid A x r := by
  obtain ⟨_,cap,z,full,live,total,space⟩ := exact_prefix A x run pos
  obtain ⟨d,path,after⟩ := TM.reachesIn_prefix_internal full (show r≤stopAt A x t from le)
  have active : d.state≠(machine A).toTM.qhalt := by
    intro halt
    have a : stopAt A x t-r≤0 := (machine A).toTM.reachesIn_le_halt after .zero halt
    rw [Nat.eq_zero_of_le_zero a] at after
    exact live ((TM.reachesIn_zero_iff.mp after) ▸ halt)
  have count : Motion.changes (Physical.model A) (packet A x).cfg r≤Own.Charge.span j (length A x) t := by
    have cut := Motion.split (Physical.model A) (packet A x).cfg r (stopAt A x t-r)
    rw [Nat.add_sub_of_le le] at cut
    exact (Nat.le_add_right _ _).trans (cut.symm.trans_le total)
  have small : Motion.radius (machine A).toTM (packet A x).cfg r (Own.Charge.span j (length A x) t) :=
    fun _ h => space _ (h.trans le)
  obtain ⟨hit,_,room⟩ := Physical.precise A x path small (Own.Charge.pos ..)
  let n := length A x
  let w := (packet A x).w
  let b := Plain.half j n t w
  have l : b≤w := min_le_left _ _
  obtain ⟨time,head,deep,size⟩ := Plain.time_fits (j:=j) (t:=t) (Size.clock A x)
    ((show r≤_ from le).trans cap) hit
  obtain ⟨C,wf,c,read⟩ := Plain.compile (P:=packet A x) (F:=Physical.model A)
    rep path (Physical.marked A x) room (Own.legal A x).1.fit hit head l time (start.trans deep.le)
  refine ⟨_,d,C,⟨path,active,room,wf,read⟩,fun G ok fee => ?_⟩
  let R := min (Own.Charge.span j n t) (2^w-1)
  let y := Motion.changes (Physical.model A) (packet A x).cfg r
  let k := Plain.scaleCost (machine A) u p
  have bound : G.length≤(k+40)*(w+2^b+R+y+1) := by
    rw [Nat.add_mul]
    exact fee.trans (Nat.add_le_add c (Nat.mul_le_mul_left 40 (show w+1≤w+2^b+R+y+1 from
      Nat.add_le_add_right (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans
        (Nat.le_add_right ..)) 1)))
  have bill := Plain.invoice (j:=j) (n:=n) (t:=t) (Size.clock A x) size
    (min_le_left (Own.Charge.span j n t) (2^w-1)) count bound
  exact ⟨ok,(RawCircuit.encode_length_le _ _ G rfl ok.2).trans (bill.trans money)⟩

theorem available (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
      ∃ t, 2≤t ∧ (length A x)^3≤K*t^2 ∧
        (∃ f, A.reachesIn t (A.initCfg ((family A).packet x)) f) ∧
        ∀ r≤stopAt A x t, Paid A x r := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  let k := rate A u p
  obtain ⟨pos,more⟩ := rate_bound A u p
  refine ⟨(16*k)^2,max u ((8*k)^2),by unfold k;positivity,fun x g => ?_⟩
  obtain ⟨start,large⟩ := max_le_iff.mp g
  obtain ⟨a,b,h⟩ := funds pos large
  let n := length A x
  let t := fuel k n
  have low : (Plain.price A u p*(n+t+1))^2≤n^3 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ more) _).trans b
  obtain ⟨f,run⟩ := initial_run A x active rep start low
  refine ⟨t,?_,h,⟨f,run⟩,fun _ le => charge A x rep start run a b le⟩
  have ample : 8*k≤Nat.sqrt n := Nat.le_sqrt.mpr (by simpa only [pow_two] using large)
  have m : 0<n := lt_of_lt_of_le (by unfold k;positivity) large
  apply (Nat.le_div_iff_mul_le (show 0<4*k by unfold k;positivity)).mpr
  have cnt := Nat.mul_le_mul_left n ample
  have gt := Nat.le_mul_of_pos_left (8*k) m
  unfold Size.width
  omega

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.charge
#print axioms CoastlineQ.Own.Cube.OriginCut.available
