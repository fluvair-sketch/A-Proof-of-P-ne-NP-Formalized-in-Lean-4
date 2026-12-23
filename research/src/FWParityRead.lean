import FWAfterEnd
import OwnCubeInspect

/-! Two counterfactual replacements force two physical reads on
the same unmodified input. The two observed times are distinct.
There is no restriction on rewinding or reusing the work tapes. -/
namespace FinalWeave.ParityRead
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open CoastlineQ.Own.Cube
open scoped Classical
noncomputable section

variable {k t : ℕ} {M : TM k} {D : W → W} {U : ℕ → ℕ}
    {p a b z : W} {H : List W} {g : Cfg k M.Q}

def Reads (M : TM k) (p : W) (H : List W) (a b z : W) (t : ℕ) :=
  let X := H ++ [a,b]
  let init := M.initCfg (pack p X)
  (∃ f, M.reachesIn t init f ∧ M.halted f) ∧
  ∃ i<a.length, ∃ j<b.length, z[i]? ≠ a[i]? ∧ z[j]? ≠ b[j]? ∧
    ∃ s<t, ∃ u<t, s≠u ∧ ∃ v w,
      M.reachesIn s init v ∧ M.reachesIn u init w ∧
      v.state≠M.qhalt ∧ w.state≠M.qhalt ∧
      v.input.head=Inspect.cellAt p X H.length+i ∧
      w.input.head=Inspect.cellAt p X (H.length+1)+j ∧
      v.input.head < w.input.head ∧ v.input.head≤s ∧ w.input.head≤u

theorem at_stop (run : M.ComputesInTime D U) (wide : widthOK p (H++[a,b]))
    (size : z.length=Shore.width p)
    (left : Feedback.Native.print D p (H++[a,b]) ≠ Feedback.Native.print D p (H++[z,b]))
    (right : Feedback.Native.print D p (H++[a,b]) ≠ Feedback.Native.print D p (H++[a,z]))
    (reach : M.reachesIn t (M.initCfg (pack p (H++[a,b]))) g)
    (halt : M.halted g) (out : g.output.HasOutput (D (pack p (H++[a,b])))) :
    Reads M p H a b z t := by
  have ha := wide a (by simp)
  have hb := wide b (by simp)
  have old : widthOK p H := fun y m => wide y (List.mem_append.mpr (.inl m))
  have more : widthOK p (H++[a]) := by
    intro x m
    rcases List.mem_append.mp m with l|r
    · exact old _ l
    rw [List.mem_singleton.mp r]
    exact ha
  obtain ⟨i,hi,ai,s,st,v,vs,vl,va,sv⟩ :=
    Inspect.observe (L:=H) (B:=[b]) run old (ha.trans size.symm) left reach halt out
  have second := Inspect.observe (L:=H++[a]) (B:=[]) (x:=b) (y:=z)
    (f:=g) (t:=t) run more (hb.trans size.symm)
  simp only [List.append_assoc,List.cons_append,List.nil_append,
    List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at second
  obtain ⟨j,hj,bj,u,ut,w,wu,wl,wb,uw⟩ := second right reach halt out
  have ordered : v.input.head < w.input.head := by
    rw [va,wb,Inspect.cellAt,Inspect.cellAt,Nat.add_mul H.length 1,one_mul]
    omega
  have ne : s≠u := by
    rintro rfl
    exact ordered.ne (congrArg (fun x : Cfg k M.Q => x.input.head)
      (TM.reachesIn_right_unique vs wu))
  exact ⟨⟨g,reach,halt⟩,i,hi,j,hj,ai,bj,s,st,u,ut,ne,v,w,vs,wu,vl,wl,va,wb,ordered,sv,uw⟩

theorem both (run : M.ComputesInTime D U) (wide : widthOK p (H++[a,b]))
    (size : z.length=Shore.width p)
    (left : Feedback.Native.print D p (H++[a,b]) ≠ Feedback.Native.print D p (H++[z,b]))
    (right : Feedback.Native.print D p (H++[a,b]) ≠ Feedback.Native.print D p (H++[a,z])) :
    ∃ t ≤ U (pack p (H++[a,b])).length, Reads M p H a b z t := by
  obtain ⟨f,t,le,reach,halt,out⟩ := run (pack p (H++[a,b]))
  exact ⟨t,le,at_stop run wide size left right reach halt out⟩

end
end FinalWeave.ParityRead
#print axioms FinalWeave.ParityRead.at_stop
#print axioms FinalWeave.ParityRead.both
