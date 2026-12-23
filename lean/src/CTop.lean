import CWeightFP

/-! One clean terminal, two public controls. Returning with the inverse
baseline enforces the same named lanes. The positive orientation choice
is a specified model, not a fact about a Turing machine. -/
namespace KnotRoundTrip.Next.Top
open Complexity BarrierRoundTrip
open PNP.TriangleSimulation (Probe)
open Thread (best Public Built ports)
open Plain (price matching sound discarded)
open Stars (W)
open Turn (outgoing incoming)
open scoped Classical
noncomputable section
variable {n : ℕ} {x y : W} {d : W → Bool}

def loop (x y : W) (d : W → Bool) := outgoing x d-incoming x y d-1
def signed (x y : W) (d : W → Bool) := outgoing x d+incoming x y d-1

theorem pair (b : Built x y) (good : sound x y d) :
    signed x y d=0 ∧ loop x y d=2*((discarded x y d).card:ℤ) ∧
    B2.same (loop x y d) ∧ (0<loop x y d ↔ 3≤price x y d) := by
  obtain ⟨a,t⟩ := Turn.baseline b good
  change signed x y d=2*0 at a
  change loop x y d=2*((discarded x y d).card:ℤ) at t
  have z := Plain.amount b d
  unfold B2.same
  omega

def addRoot (x a : W) := Peak.refusal x a || Thread.standard x a

theorem public_extra : Public addRoot :=
  (Peak.public_gate.or Thread.cheap).of_iff (fun _ => Bool.or_eq_true_iff.symm)

theorem safe (b : Built x y) : sound x y (addRoot x) := by
  intro a h no
  exact Peak.globally b _ h (Bool.or_eq_false_iff.mp no).1

theorem changed (i : Fin n) (b : Built (Peak.source i) y) :
    discarded (Peak.source i) y (addRoot (Peak.source i))={Shores.repeated (Peak.source i) false} := by
  let x := Peak.source i
  let o := Shores.repeated x false
  have m := (Plain.tight b _).mp ⟨Peak.globally b,Peak.one i b⟩
  have addr : o∈ports x := Thread.allowed.mpr List.length_replicate
  have ne : o≠Peak.addr i := by
    intro e
    have h := congrArg Shores.side e
    rw [show Shores.side o=false from Shores.repeated_side _ _] at h
    exact Bool.false_ne_true h
  have liveAt : Stars.live y o := by
    have v := (b.2.1 _).mpr (Thread.allowed.mp addr)
    have u := (Thread.missing b _).mpr (Peak.highest i)
    exact Classical.byContradiction fun no =>
      ne ((Thread.singleton b u o).mp ⟨v,no⟩)
  ext a
  rw [discarded,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨v,hit,live⟩
    rcases Bool.or_eq_true_iff.mp hit with old|extra
    · rw [m _ v,Thread.marked,decide_eq_true_eq] at old
      exact (old.2 live).elim
    exact of_decide_eq_true extra
  · rintro rfl
    exact ⟨addr,Bool.or_eq_true_iff.mpr (.inr (decide_eq_true rfl)),liveAt⟩

theorem one_three (i : Fin n) (b : Built (Peak.source i) y) :
    let x := Peak.source i
    sound x y (Peak.refusal x) ∧ sound x y (addRoot x) ∧
    price x y (Peak.refusal x)=1 ∧ price x y (addRoot x)=3 ∧
    signed x y (Peak.refusal x)=0 ∧ signed x y (addRoot x)=0 ∧
    loop x y (Peak.refusal x)=0 ∧ loop x y (addRoot x)=2 ∧
    (∀ d : W → Bool, sound x y d →
      Turn.first d (Peak.addr i)=1 ∧ Turn.second y d (Peak.addr i)=0) := by
  have r := pair b (Peak.globally b)
  have q := pair b (safe b)
  have cost : price (Peak.source i) y (addRoot (Peak.source i))=3 := by
    rw [Plain.amount b,changed i b,Finset.card_singleton]
  refine ⟨Peak.globally b,safe b,Peak.one i b,cost,r.1,q.1,?_,?_,?_⟩
  · have z := Peak.one i b
    unfold loop;rw [Turn.variation b (Peak.globally b),z];decide
  · exact q.2.1.trans (by rw [changed i b,Finset.card_singleton];decide)
  · intro d good
    have hole := (Thread.missing b _).mpr (Peak.highest i)
    have j := Plain.says_no b hole d good
    rw [Turn.second,Turn.first,j,Thread.marked,decide_eq_true hole]
    exact ⟨rfl,rfl⟩

/-- A public and sound counterexample to forcing EXACTLY 3, even
on an adaptively chosen input. It never claims the second channel. -/
theorem never_three (b : Built x y) : sound x y (fun _ => true) ∧
    5 ≤ price x y (fun _ => true) := by
  let z := Shores.repeated x false
  let p := Positive.Lap.probe x
  let t := Shores.repeated x true
  have zp : z≠p := (Positive.Lap.above _).ne
  have zt : z≠t := fun h => Bool.false_ne_true (by
    have e := congrArg Shores.side h
    rwa [show Shores.side z=false from Shores.repeated_side _ _,
      show Shores.side t=true from Shores.repeated_side _ _] at e)
  have pt : p≠t := fun h => Bool.false_ne_true (by
    have e := congrArg Shores.side h
    rwa [show Shores.side p=false from rfl,show Shores.side t=true from Shores.repeated_side _ _] at e)
  have le : 3 ≤ (ports x).card := by
    have sub : ({z,p,t} : Finset W) ⊆ ports x := by
      intro a h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact Thread.allowed.mpr List.length_replicate
      · exact Thread.allowed.mpr (Positive.Lap.width x)
      · exact Thread.allowed.mpr List.length_replicate
    have k := Finset.card_le_card sub
    simpa [zp,zt,pt] using k
  have ok : sound x y (fun _ => true) := by intro a h no;contradiction
  have c : outgoing x (fun _ => true)=((ports x).card:ℤ) := by
    simp [outgoing,Turn.first,Thread.bit]
  have paid := Turn.variation b ok
  have z' := Turn.telescope b (fun _ => true)
  exact ⟨ok,by omega⟩

variable {J : Type} [Fintype J]

theorem boundaries (p : J → Probe) (ok : ∀ j, Compare.Eligible (p j))
    {F G : W → W} (fp : F∈FP) (gp : G∈FP) :
    ∃ B, ∀ r≥B, ∃ x∈Shores.SAT3, x.length=Wide.L (2*(r*r)) ∧
    ∀ y, Built x y →
      (∀ d, sound x y d → Cost.respects p F G x d →
        2^(r*r) ≤ (discarded x y d).card ∧ signed x y d=0 ∧
        (2:ℤ)*2^(r*r) ≤ loop x y d) ∧
      sound x y (Shape.gate x) ∧ price x y (Shape.gate x)≤3+2^(162*(r*r)+1) := by
  obtain ⟨B,h⟩ := Wide.eventual p ok fp gp
  refine ⟨B+1,fun r big => ?_⟩
  obtain ⟨x,s,l,z⟩ := h r (by omega)
  refine ⟨x,s,l,fun y b => ⟨fun d g t => ?_,Shape.safe b,Shape.scales b (by omega) l⟩⟩
  have pay := z y b d g t
  rw [Plain.amount b] at pay
  have ge : 2^(r*r) ≤ (discarded x y d).card := by omega
  refine ⟨ge,(pair b g).1,?_⟩
  rw [(pair b g).2.1]
  exact_mod_cast Nat.mul_le_mul_left 2 ge

end
end KnotRoundTrip.Next.Top
