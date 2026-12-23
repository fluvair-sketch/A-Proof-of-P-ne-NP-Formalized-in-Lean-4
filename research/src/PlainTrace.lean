import PlainReturn
import FirstLoss
import Palette

/-! A path-local obstruction. These are literal, ordered prefixes of
ONE proposed certificate, not two witnesses, histories, or circuits.
A repeated observation may be followed by two different bits along
that word. Neither move is claimed to be globally forced. -/
namespace BarrierRoundTrip.Plain.Trace
open Complexity
open Stars (W)
open Recovery (pulse done Win win_succ)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def label (k : ℕ) (x p : W) := signature k (pair x p)
def occurs (p t u : W) (b : Bool) := p <+: u ∧ u++[b] <+: t
def disagree (read : W → List ℕ) (p t u v : W) (b : Bool) :=
  p <+: u ∧ u++[b] <+: v ∧ v++[!b] <+: t ∧ read u = read v

/-- Each successive segment starts strictly after both selected bits of
the preceding one. The final word w stays the same throughout. -/
def chain (read : W → List ℕ) (p w : W) : ℕ → Prop
  | 0 => p <+: w
  | n+1 => ∃ u v b, disagree read p w u v b ∧ chain read (v++[!b]) w n

def clean (read : W → List ℕ) (p t : W) := ¬∃ u v b, disagree read p t u v b

theorem order {read : W → List ℕ} {p t u v : W} {b : Bool}
    (h : disagree read p t u v b) :
    p.length ≤ u.length ∧ u.length < v.length ∧ v.length < t.length := by
  exact ⟨h.1.length_le,by simpa using h.2.1.length_le,by simpa using h.2.2.1.length_le⟩

theorem length {read : W → List ℕ} {p w : W} {n : ℕ} (h : chain read p w n) :
    p.length + 2*n ≤ w.length := by
  induction n generalizing p with
  | zero => simpa using (show p <+: w from h).length_le
  | succ n ih =>
    obtain ⟨u,v,b,h,t⟩ := h
    obtain ⟨l,r,_⟩ := order h
    have more := ih t
    simp only [List.length_append,List.length_cons,List.length_nil] at more
    omega

private theorem ordered {read : W → List ℕ} {p t u v : W} {b c : Bool}
    (first : occurs p t u b) (second : occurs p t v c)
    (same : read u = read v) (lt : u.length < v.length) (ne : b≠c) :
    disagree read p t u v b := by
  have pre : v <+: t := (List.prefix_append v [c]).trans second.2
  have inside : u++[b] <+: v :=
    List.prefix_of_prefix_length_le first.2 pre (by simpa using lt)
  have e : (!b)=c := (by decide : ∀ i j : Bool, i≠j → (!i)=j) b c ne
  exact ⟨first.1,inside,by rw [e];exact second.2,same⟩

theorem consistent {read : W → List ℕ} {p t u v : W} {b c : Bool}
    (ok : clean read p t) (a : occurs p t u b) (d : occurs p t v c)
    (eq : read u=read v) : b=c := by
  by_contra ne
  rcases lt_trichotomy u.length v.length with lt|e|gt
  · exact ok ⟨_,_,_,ordered a d eq lt ne⟩
  · have le : (u++[b]).length=(v++[c]).length := by simp [e]
    have same := (List.prefix_of_prefix_length_le a.2 d.2 le.le).eq_of_length le
    have last : [b]++u.reverse=[c]++v.reverse := by
      simpa only [List.reverse_append,List.reverse_singleton] using congrArg List.reverse same
    exact ne (List.cons.inj last).1
  · exact ok ⟨_,_,_,ordered d a eq.symm gt (Ne.symm ne)⟩

theorem table {read : W → List ℕ} {p t : W} (ok : clean read p t) :
    ∃ d : Palette.Table, ∀ u b, occurs p t u b → d (read u)=b := by
  let d : Palette.Table := fun s => decide (∃ v, occurs p t v true ∧ read v=s)
  refine ⟨d,fun u b hit => ?_⟩
  cases b
  · exact decide_eq_false (fun ⟨v,a,e⟩ => (Ne.symm Bool.false_ne_true) (consistent ok a hit e))
  · exact decide_eq_true ⟨u,hit,rfl⟩

/-- Stop just before the earliest inconsistent decision. No search for
this decision is part of the polynomial program. -/
theorem earliest {read : W → List ℕ} {p w : W} (bad : ¬clean read p w) :
    ∃ u v b, disagree read p w u v b ∧ clean read p v := by
  let E := fun n : ℕ => ∃ u v b, disagree read p w u v b ∧ v.length=n
  obtain ⟨u,v,b,h⟩ := not_not.mp bad
  have hit : ∃ n, E n := ⟨_,u,v,b,h,rfl⟩
  obtain ⟨a,c,t,conf,e⟩ := Nat.find_spec hit
  refine ⟨_,_,_,conf,?_⟩
  rintro ⟨s,z,r,zbad⟩
  have cw := (List.prefix_append c [!t]).trans conf.2.2.1
  have earlier : E z.length := ⟨s,z,r,⟨zbad.1,zbad.2.1,zbad.2.2.1.trans cw,zbad.2.2.2⟩,rfl⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' hit earlier)) ((order zbad).2.2.trans_eq e)

/-- On the clean prefix, one menu entry follows the word exactly, or
the verifier has already succeeded. -/
theorem follow {k : ℕ} {x p t : W} (pre : p <+: t) (ok : clean (label k x) p t) :
    ∃ H ∈ Palette.menu k, ∃ i : ℕ, i ≤ t.length ∧
      ((pulse H)^[i] (pair x p) ∈ done ∨ (pulse H)^[i] (pair x p)=pair x t) := by
  obtain ⟨d,hd⟩ := table ok
  let H := Palette.test k d
  refine ⟨H,Palette.covers k d,?_⟩
  obtain ⟨s,rfl⟩ := pre
  induction s using List.reverseRecOn with
  | nil => exact ⟨0,Nat.zero_le _,Or.inr (by simp)⟩
  | append_singleton s b ih =>
    rw [← List.append_assoc] at hd ok ⊢
    let u := p++s
    have extend : u <+: u++[b] := List.prefix_append _ _
    have ok' : clean (label k x) p u := by
      rintro ⟨a,c,t,bad⟩
      exact ok ⟨a,c,t,bad.1,bad.2.1,bad.2.2.1.trans extend,bad.2.2.2⟩
    have hd' (a : W) (t : Bool) (q : occurs p u a t) :
        d (label k x a)=t := hd _ _ ⟨q.1,q.2.trans extend⟩
    obtain ⟨i,le,out⟩ := ih ok' hd'
    rcases out with good|atU
    · exact ⟨i,le.trans extend.length_le,Or.inl good⟩
    by_cases stop : pair x u ∈ done
    · exact ⟨i,le.trans extend.length_le,Or.inl (atU.symm ▸ stop)⟩
    have choose : decide (pair x u ∈ H)=b := by
      have pick := hd u b ⟨List.prefix_append _ _,List.prefix_rfl⟩
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff]
      change d (label k x u)=true ↔ _
      rw [pick]
    refine ⟨i+1,by rw [List.length_append,List.length_singleton];exact Nat.succ_le_succ le,Or.inr ?_⟩
    rw [Function.iterate_succ_apply',atU,pulse,ite_eq_right stop,choose]
    exact List.append_assoc (delimit x) u [b]

end
end BarrierRoundTrip.Plain.Trace
#print axioms BarrierRoundTrip.Plain.Trace.earliest
#print axioms BarrierRoundTrip.Plain.Trace.follow
