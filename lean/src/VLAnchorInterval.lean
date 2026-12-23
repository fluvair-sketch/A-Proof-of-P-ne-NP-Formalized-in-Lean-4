import VLAnchorLex

/-! Every eligible address from a hidden witness up to, but excluding,
its public anchor necessarily occurs in the SAT branch. No knowledge
of the least or greatest hidden witness is needed to run the reduction.
-/
namespace VerifierLift.Anchor
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip
open Source (Word)
open Shores (span payload)
open Loop (live)
variable {x y u v t s w : Word} {m : ℕ}

def front (t : Word) := t++[true,false,true,false,false,false]
def stem (t : Word) := true :: doubleBits (front t)
def gap (y t : Word) := y.length+1-(t.length+7)

theorem front_len (t : Word) : (front t).length=t.length+6 := by simp [front]

theorem anchor_form (room : t.length+8 ≤ y.length+1) :
    anchor y t=stem t ++ true::true::pair (List.replicate (gap y t) false) [false] := by
  have before : t++Pinned.easy=front t ++ [true,false] := by
    unfold front
    rw [List.append_assoc];rfl
  have d : gap y t=y.length+1-(t++Pinned.easy).length+1 := by
    rw [List.length_append,Pinned.easy_length,gap];omega
  have e : fill y (t++Pinned.easy) = front t ++ true::List.replicate (gap y t) false := by
    rw [fill,d,List.replicate_succ]
    conv_lhs => lhs;rw [before]
    rw [List.append_assoc];rfl
  unfold anchor send stem
  rw [e,pack,pair_cons_eq]
  rfl

theorem payload_stem (t z : Word) :
    payload (stem t++z)=front t++pairFst z := by
  simp only [stem,payload,List.cons_append,List.drop_succ_cons,List.drop_zero,strip]

theorem gate_stem (e : t.length=m) (z : Word) :
    Assignment.get (payload (stem t++z)) (6+m) = Assignment.get (pairFst z) 0 := by
  rw [payload_stem,Assignment.get,Assignment.get,
    List.getElem?_append_right (by rw [front_len,e];omega),front_len,e,
    show 6+m-(m+6)=0 by omega]

theorem open_anchor (x : Word) (e : t.length=m) :
    ¬hidden m (board m x) (anchor (board m x) t) := by
  intro h
  have a := h.2
  rw [anchor_form (by rw [e];exact ample m x),gate_stem e] at a
  exact Bool.false_ne_true a.symm

theorem high_to_right (e : t.length=m) (on' : live y (stem t++u))
    (flag : Assignment.get (payload (stem t++u)) (6+m) = true) :
    true::true::pair (List.replicate (gap y t) false) [false] ≤ u := by
  rw [gate_stem e] at flag
  obtain ⟨z,rfl⟩ := head_high flag
  have size := on'.1.1
  have bound := ThreeSAT.witness_length_le _ _ (Loop.positive on').2
  rw [payload_stem,List.length_append,front_len] at bound
  change t.length+6+((pairFst z).length+1) ≤ y.length+1 at bound
  rw [stem,List.length_append,List.length_cons,doubleBits_length,front_len,
    List.length_cons,List.length_cons,span] at size
  have a : z.length=2*gap y t+3 := by unfold gap;omega
  have b : (pairFst z).length≤gap y t := by unfold gap;omega
  exact List.cons_le_cons true (List.cons_le_cons true (end_min z a b))

def Interval (m : ℕ) (y a w : Word) :=
  live y a ∧ live y w ∧ w<a ∧ ¬hidden m y a ∧
    ∀ v, live y v → w≤v → v<a → hidden m y v

theorem block (hit : x ∈ SAT.language) (e : t.length=m) :
    ∃ w, Interval m (board m x) (anchor (board m x) t) w := by
  obtain ⟨z,hw⟩ := hidden_yes m hit e
  let w := send (board m x) (t++(PanelFormula.candidate Pinned.switch++z))
  have real : live (board m x) w := written hw
  have low : ∃ r, w=stem t ++ false::false::r := by
    have h : (t++(PanelFormula.candidate Pinned.switch++z)) =
        front t ++ (false::false::z) := by
      unfold front
      rw [List.append_assoc];rfl
    unfold w send fill
    rw [h,List.append_assoc,List.cons_append,List.cons_append,pack,pair_cons_eq]
    exact ⟨_,rfl⟩
  obtain ⟨r,hr⟩ := low
  have up := anchor_form (t:=t) (y:=board m x) (by rw [e];exact ample m x)
  refine ⟨w,anchor_good _ e,real,?_,open_anchor _ e,?_⟩
  · rw [hr,up]
    exact List.append_left_lt (List.cons_lt_cons_iff.mpr (Or.inl (by decide)))
  · intro v hv lo hi
    rw [hr] at lo
    rw [up] at hi
    obtain ⟨q,rfl,_,lt⟩ := common lo hi
    exact ⟨hv,Bool.eq_false_iff.mpr (fun ok => not_lt_of_ge (high_to_right e hv ok) lt)⟩

end
end VerifierLift.Anchor
