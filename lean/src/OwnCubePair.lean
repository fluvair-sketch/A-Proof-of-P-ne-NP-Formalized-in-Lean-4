import OwnCubeRoll

/-! Pin two prescribed mandatory rows of the *same* core. A new
challenge still has a feasible answer, and the global programs must
output one of the two prescribed defects. No row list is supplied to
the refuter. The chooser is charged for its entire list. -/
namespace CoastlineQ.Own.Cube
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p x y z c w : W} {T : Finset W} {S : List W} {A R a d : W → W}

def rest (T : Finset W) (x y : W) := ((T.erase x).erase y).toList

structure PairFace (p : W) (T : Finset W) (x y : W) (S : List W) : Prop where
  core : Core p T
  left : x∈forcedSet p
  right : y∈forcedSet p
  apart : x≠y
  keep : ∀ z, z∈S ↔ z∈T ∧ z≠x ∧ z≠y

theorem pairFace (core : Core p T) (l : x∈forcedSet p) (r : y∈forcedSet p)
    (diff : x≠y) : PairFace p T x y (rest T x y) := by
  refine ⟨core,l,r,diff,fun z => ?_⟩
  simp only [rest,Finset.mem_toList,Finset.mem_erase]
  tauto

theorem rest_count (core : Core p T) (l : x∈forcedSet p) (r : y∈forcedSet p)
    (diff : x≠y) : (rest T x y).length+2=T.card := by
  have v := Finset.card_erase_add_one (all_cores core l)
  have u := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm diff,all_cores core r⟩)
  rw [rest,Finset.length_toList]
  omega

theorem Fault.pass (h : Fault p c x) (valid : p∈Shore.dom) (z : W) :
    demand p c z ↔ z≠x := by
  by_cases len : z.length=Shore.width p
  · exact not_not.symm.trans (not_congr (h.2.2 z len))
  obtain ⟨_,k⟩ := Shore.contract
  exact iff_of_true (k.off _ _ _ valid len) (fun e => len (e ▸ h.2.1))

theorem Fault.same (h : Fault p c x) (k : Fault p w x) (valid : p∈Shore.dom) :
    ∀ z, demand p c z ↔ demand p w z :=
  fun z => (h.pass valid z).trans (k.pass valid z).symm

namespace PairFace

theorem typed (f : PairFace p T x y S) : widthOK p S :=
  fun z m => f.core.typed _ ((f.keep z).mp m).1

theorem gap (f : PairFace p T x y S) (v : W) : ¬forcedSet p ⊆ (v::S).toFinset := by
  intro all
  have l : x=v := (List.mem_cons.mp (List.mem_toFinset.mp (all f.left))).resolve_right
    (fun h => ((f.keep x).mp h).2.1 rfl)
  have r : y=v := (List.mem_cons.mp (List.mem_toFinset.mp (all f.right))).resolve_right
    (fun h => ((f.keep y).mp h).2.2 rfl)
  exact f.apart (l.trans r.symm)

theorem strong (f : PairFace p T x y S) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (fav : Prefers A) (audit : Crossing.contest R) :
    Orient.Strong p S (offer A p S) (defend R p) := by
  intro v h
  apply respond valid no fav audit _ (f.gap v)
  intro z m
  rcases List.mem_cons.mp m with rfl|u
  · exact h
  exact f.typed _ u

theorem legal (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (audit : Crossing.contest R) (good : Orient.Strong p S a (defend R p)) :
    Legal p S a (defend R p) := by
  refine ⟨fun v h => (good v h).1,fun c fee => ?_⟩
  exact (audit p valid c).mp (fun g => no ((Shore.original _).mpr ⟨valid,c,fee,g⟩))

theorem dichotomy (f : PairFace p T x y S) (m : z∈forcedSet p) (out : z∉S) :
    z=x ∨ z=y := by
  by_contra! n
  exact out ((f.keep _).mpr ⟨all_cores f.core m,n⟩)

theorem range (f : PairFace p T x y S) (good : Orient.Strong p S a d)
    (h : z.length=Shore.width p) :
    Fault p (a z) (d (a z)) ∧ (d (a z)=x ∨ d (a z)=y) ∧ d (a z)≠z := by
  obtain ⟨_,solo,m,out⟩ := good z h
  exact ⟨solo,f.dichotomy m (fun e => out (List.mem_toFinset.mpr (List.mem_cons_of_mem _ e))),
    fun e => out (List.mem_toFinset.mpr (List.mem_cons.mpr (.inl e)))⟩

theorem swap (f : PairFace p T x y S) (good : Orient.Strong p S a d) :
    d (a x)=y ∧ d (a y)=x ∧ Fault p (a x) y ∧ Fault p (a y) x ∧ a x≠a y := by
  obtain ⟨l,u,n⟩ := f.range good (member.mp f.left).1
  obtain ⟨r,v,m⟩ := f.range good (member.mp f.right).1
  have eq := u.resolve_left n
  have eq' := v.resolve_right m
  rw [eq] at l
  rw [eq'] at r
  exact ⟨eq,eq',l,r,fun e => f.apart (eq'.symm.trans ((congrArg d e.symm).trans eq))⟩

theorem support (f : PairFace p T x y S) (good : Orient.Strong p S a d)
    (u : Feedback.Native.Ring (Shore.width p) a d) :
    u.failures={x,y} := by
  have sub : u.failures ⊆ ({x,y} : Finset W) := by
    intro z m
    obtain ⟨v,h,rfl⟩ := Finset.mem_image.mp m
    simpa only [Finset.mem_insert,Finset.mem_singleton] using (f.range good (u.actual h)).2.1
  let g := fun _ : Fin (Shore.width p) => false
  let i : Fin u.n := ⟨0,u.pos⟩
  have h := Orient.targets u g i true
  have k := Orient.targets u g i false
  have b := Orient.different u g i
  have v := sub h
  have w := sub k
  simp only [Finset.mem_insert,Finset.mem_singleton] at v w
  apply Finset.Subset.antisymm sub
  intro z m
  rcases v with r|r <;> rcases w with s|s
  · exact (b (r.trans s.symm)).elim
  · rw [r] at h; rw [s] at k
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> assumption
  · rw [r] at h; rw [s] at k
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> assumption
  exact (b (r.trans s.symm)).elim

end PairFace
end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.Fault.same
#print axioms CoastlineQ.Own.Cube.PairFace.swap
#print axioms CoastlineQ.Own.Cube.PairFace.support
