import OwnCubeTwinsBits

/-! One fixed machine and one descriptor at all sufficiently long
lengths. Each free edge exchanges positive and negative pages. At
the all-zero center the same witness handles the positive side of
every edge. Neither side is a qualified page. -/
namespace CoastlineQ.Own.Cube.Twins
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (Bits)
open scoped Classical
noncomputable section

/-- The short-word parity description is supported by actual
paddings, even when those paddings must exceed an arbitrary cutoff. -/
theorem realize (H : ℕ) :
    ∃ L, ∀ y : Bits, L≤y.length → ∃ d≥H,
      Shore.page source d=Cylinder.code source y ∧ ¬Shore.real source d ∧
      (Shore.page source d∈Shore.Q ↔ parity y=false) ∧
      (parity y=false → ∃ C, Paid source d C) := by
  obtain ⟨U,read⟩ := cylinder
  obtain ⟨V,out⟩ := not_real
  refine ⟨max (max U V) (H+(Cylinder.desc source).length).size,fun y bound => ?_⟩
  obtain ⟨large,room⟩ := max_le_iff.mp bound
  obtain ⟨long,unbound⟩ := max_le_iff.mp large
  obtain ⟨d,lower,eq⟩ := Cylinder.page source H y room
  have len : V≤(Shore.page source d).length := by
    rw [eq,Cylinder.size]
    exact unbound.trans (Nat.le_add_left _ _)
  have answer : Shore.page source d∈Shore.Q ↔ parity y=false := by
    rw [eq];exact read y long
  exact ⟨d,lower,eq,out d len,answer,fun z => payable _ _ (answer.mpr z)⟩

/-- No condition on the other free bits. The ordered flip is
from false to true; the yes side can be either endpoint. -/
theorem edges (H : ℕ) :
    ∃ L, ∀ u v : Bits, L≤u.length+1+v.length →
      ∃ d≥H, ∃ e≥H,
        Shore.page source d=Cylinder.code source (u++false::v) ∧
        Shore.page source e=Cylinder.code source (u++true::v) ∧
        Needle.Flip (Shore.page source d) (Shore.page source e) (location source u.length) ∧
        ¬Shore.real source d ∧ ¬Shore.real source e ∧
        ((Shore.page source d∈Shore.Q ∧ (∃ C, Paid source d C) ∧ Shore.page source e∉Shore.Q) ∨
         (Shore.page source e∈Shore.Q ∧ (∃ C, Paid source e C) ∧ Shore.page source d∉Shore.Q)) := by
  obtain ⟨L,ok⟩ := realize H
  refine ⟨L,fun u v l => ?_⟩
  obtain ⟨d,ld,x,nx,qx,cx⟩ := ok (u++false::v)
    (by rw [List.length_append,List.length_cons];omega)
  obtain ⟨e,le,y,ny,qy,cy⟩ := ok (u++true::v)
    (by rw [List.length_append,List.length_cons];omega)
  refine ⟨d,ld,e,le,x,y,by rw [x,y];exact free_flip _ _ _,nx,ny,?_⟩
  cases eq : parity (u++false::v) with
  | false =>
    have opposite : parity (u++true::v)=true := by rw [flip,eq];rfl
    exact .inl ⟨qx.mpr eq,cx eq,fun h => (Ne.symm Bool.false_ne_true) (opposite.symm.trans (qy.mp h))⟩
  | true =>
    have opposite : parity (u++true::v)=false := by rw [flip,eq];rfl
    exact .inr ⟨qy.mpr opposite,cy opposite,fun h => (Ne.symm Bool.false_ne_true) (eq.symm.trans (qx.mp h))⟩

/-- One legal central code. Each specified neighbor has no valid
code of any shape within the original cubic budget. -/
structure Star (n d m : ℕ) (C : RawCircuit) : Prop where
  total : n=Cylinder.overhead source+m
  free : 0<m
  center : Shore.page source d=Cylinder.code source (zero m)
  length : (Shore.page source d).length=n
  yes : Shore.page source d∈Shore.Q
  code : Paid source d C
  out : ¬Shore.real source d
  neighbor : ∀ i<m,
    let e := d+2^i
    Shore.page source e=Cylinder.code source (unit m i) ∧
    (Shore.page source e).length=n ∧
    Needle.Flip (Shore.page source d) (Shore.page source e) (location source i) ∧
    Shore.page source e∉Shore.Q ∧ ¬Shore.real source e ∧
    ∀ c : Bits, ¬Bare.Valid (Shore.page source e) c

theorem star (H : ℕ) :
    ∃ N, ∀ n≥N, ∃ d≥H, ∃ m C, Star n d m C := by
  obtain ⟨U,read⟩ := cylinder
  obtain ⟨V,out⟩ := not_real
  let D := (Cylinder.desc source).length
  let L := max (max U V) (D+H).size
  refine ⟨Cylinder.overhead source+L+1,fun n large => ?_⟩
  let m := n-Cylinder.overhead source
  have eq : n=Cylinder.overhead source+m := by unfold m;omega
  have pos : 0<m := by omega
  have ready : L≤m := by omega
  obtain ⟨a,b⟩ := max_le_iff.mp ready
  obtain ⟨u,v⟩ := max_le_iff.mp a
  have high : D+H<2^m := Nat.size_le.mp b
  have enough : (Cylinder.desc source).length≤2^m :=
    (Nat.le_add_right D H).trans high.le
  let d := basePad source m
  have pay : H≤d := by change H≤2^m-D;omega
  have origin : Shore.page source d=Cylinder.code source (zero m) := base_page _ enough
  have plain : (zero m).length=m := List.length_replicate ..
  have size : (Shore.page source d).length=n := by
    rw [origin,Cylinder.size,plain]
    exact eq.symm
  have yes : Shore.page source d∈Shore.Q := by
    rw [origin]
    exact (read _ (u.trans_eq plain.symm)).mpr (even _)
  obtain ⟨C,paid⟩ := payable _ _ yes
  have big : V≤n := v.trans ((Nat.le_add_left _ _).trans_eq eq.symm)
  refine ⟨d,pay,m,C,eq,pos,origin,size,yes,paid,out d (big.trans_eq size.symm),?_⟩
  intro i li
  have right : Shore.page source (d+2^i)=Cylinder.code source (unit m i) := neighbor_page _ enough li
  have edit : Needle.Flip (Shore.page source d) (Shore.page source (d+2^i)) (location source i) := by
    rw [origin,right]
    exact free_at source li
  have same := edit.1.symm.trans size
  have no : Shore.page source (d+2^i)∉Shore.Q := by
    rw [right]
    exact fun h => (Ne.symm Bool.false_ne_true) ((odd m i).symm.trans
      ((read _ (u.trans_eq (unit_length li).symm)).mp h))
  exact ⟨right,same,edit,no,out _ (big.trans_eq same.symm),
    fun c h => no ((Shore.original _).mpr ⟨h.1,c,h.2⟩)⟩

/-- The least free bit already suffices. The actual numerical
padding parameters are consecutive, with both pages of length n. -/
theorem twins (H : ℕ) :
    ∃ N, ∀ n≥N, ∃ d≥H,
      (Shore.page source d).length=n ∧ (Shore.page source (d+1)).length=n ∧
      Needle.Flip (Shore.page source d) (Shore.page source (d+1)) (location source 0) ∧
      Shore.page source d∈Shore.Q ∧ (∃ C, Paid source d C) ∧
      Shore.page source (d+1)∉Shore.Q ∧
      ¬Shore.real source d ∧ ¬Shore.real source (d+1) := by
  obtain ⟨N,make⟩ := star H
  refine ⟨N,fun n high => ?_⟩
  obtain ⟨d,l,_,C,s⟩ := make n high
  obtain ⟨_,same,edit,no,out,_⟩ := s.neighbor 0 s.free
  exact ⟨d,l,s.length,same,edit,s.yes,⟨C,s.code⟩,no,s.out,out⟩

end
end CoastlineQ.Own.Cube.Twins
#print axioms CoastlineQ.Own.Cube.Twins.realize
#print axioms CoastlineQ.Own.Cube.Twins.edges
#print axioms CoastlineQ.Own.Cube.Twins.star
#print axioms CoastlineQ.Own.Cube.Twins.twins
