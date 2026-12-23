import GResidual

/-! Even the constant public gate can have exponentially large
exponent. No computational lower bound for SAT follows from the
cost of printing *that particular* object. -/
namespace KnotRoundTrip.Next.TwistWord
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Built allowed)
open Stars (W)
open Shores (span payload)
open Register (deny origin)
open VerifierLift.Area (Bin accepts fraction)
open scoped Classical
noncomputable section

def embed (x : W) (a : Bin (x.length+1)) := Shape.encode (span x) (List.ofFn a)
theorem inject (x : W) : Function.Injective (embed x) := by
  intro a b eq
  have e := congrArg payload eq
  simp only [embed,Shape.decoded] at e
  exact List.ofFn_injective e

theorem candidates (x : W) :
    (Finset.univ.filter (fun a : Bin (x.length+1) =>
      ThreeSAT.Witness x (List.ofFn a))).card ≤ (positive x deny).card := by
  let T := Finset.univ.filter (fun a : Bin (x.length+1) =>
    ThreeSAT.Witness x (List.ofFn a))
  have sub : T.image (embed x)⊆positive x deny := by
    intro u h
    obtain ⟨v,m,rfl⟩ := Finset.mem_image.mp h
    have w : ThreeSAT.Witness x (List.ofFn v) := (Finset.mem_filter.mp m).2
    have c : Thread.candidate x (embed x v) := Shape.accepted w
    have ne : embed x v≠origin x := by
      intro eq
      have h : Shores.side (embed x v)=true := rfl
      rw [eq,origin,Shores.repeated_side] at h;contradiction
    have normal : Sign.normal x (embed x v) := by
      refine ⟨c,.inr ?_⟩
      rw [c.1,embed,Shape.decoded]
    exact Finset.mem_filter.mpr ⟨allowed.mpr c.1,ne,normal,rfl⟩
  have e := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (inject x)] at e

theorem high {x y : W} (b : Built x y) (yes : x∈ThreeSAT.language) :
    2^(x.length-Nat.sqrt x.length) ≤ 1+(index x deny).natAbs := by
  let n := x.length
  let a : Bin n := x.get
  let s := Nat.sqrt n+1
  have h : n≤s^2 := (Nat.lt_succ_sqrt' _).le
  have code : List.ofFn a=x := List.ofFn_get _
  have t := fraction (x:=a) h (by rw [code];exact yes)
  have e : accepts a=(fun v => ThreeSAT.Witness x (List.ofFn v)) := by
    funext v;unfold accepts;rw [code]
  rw [e] at t
  simp only [Bin,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at t
  have bound := t.trans (Nat.mul_le_mul_left (2^s) (candidates x))
  have eq : s+(n-Nat.sqrt n)=n+1 := by
    have le := Nat.sqrt_le_self n
    unfold s;omega
  have needed : 2^(n-Nat.sqrt n) ≤ (positive x deny).card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2:ℕ)^s)
    rwa [←pow_add,eq]
  have e := oriented b deny
  rw [Plain.unit b] at e
  change 2^(n-Nat.sqrt n)≤_
  omega

theorem costs {x y : W} (_b : Built x y) (d : Register.Gate) (i : Weave.OddCube.Corner) :
    (whole x y d i).length≤22*2^span x := by
  have upper (L : List W) : (L.flatMap (atom x y (Guard.extra d x) i)).length≤22*L.length := by
    induction L with
    | nil => simp
    | cons a l ih =>
      have h : (raw x y (Guard.extra d x) i a).length≤22 := (Brunnian.meaning _ _ _ _ _ _).2.2.2
      have len : (atom x y (Guard.extra d x) i a).length≤22 := by
        rw [atom];split
        · exact h
        simpa only [Universal.opposite,List.length_map,List.length_reverse] using h
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have h := upper (Thread.ports x).toList
  rwa [Finset.length_toList,Plain.size_of_ports] at h

end
end KnotRoundTrip.Next.TwistWord
