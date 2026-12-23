import OwnCubeHole

/-! Physical read obligations on positive inputs. A total algorithm
need not decide membership and may output anything on negative inputs.
In each single positive run it sees all but at most two free bits. -/
namespace CoastlineQ.Own.Cube.Hull
open Complexity Complexity.TM
open KnotRoundTrip.Next
open Needle
open scoped Classical
noncomputable section

variable {j k t n : ℕ} {M : TM k} {A : TM j} {F : Bits → Bits}
    {w z p : Bits} {f : Cfg k M.Q}

def Seen (M : TM k) (p w : Bits) (t i : ℕ) :=
  ∃ s<t, ∃ u, M.reachesIn s (M.initCfg (pair p w)) u ∧ u.state≠M.qhalt ∧
    u.input.head=2*p.length+3+i

def hidden (M : TM k) (p w : Bits) (t : ℕ) :=
  (Finset.range w.length).filter fun i => ¬Seen M p (w++[true]) t i

theorem simulate (path : M.reachesIn t (M.initCfg (pair p w)) f)
    (eq : ∀ i, Seen M p w t i → z[i]?=w[i]?) :
    ∀ s≤t, (sim M p).state z s=(sim M p).state w s := by
  intro s h
  induction s with
  | zero => rfl
  | succ s ih =>
    obtain ⟨u,start,_⟩ := TM.reachesIn_prefix_internal path (Nat.le_of_lt h)
    have live : u.state≠M.qhalt := fun bad => (Nat.not_le_of_lt h)
      (M.reachesIn_le_halt path start bad)
    rw [Probe.state,Probe.state,ih (Nat.le_of_lt h),state_eq M p start]
    by_cases small : u.input.head<2*p.length+3
    · exact independent M p (project M u) small z w
    have seen : Seen M p w t ((sim M p).ask (project M u)) := by
      refine ⟨s,h,u,start,live,?_⟩
      change u.input.head=2*p.length+3+offset p u.input.head
      rw [offset,delimit_length];omega
    rw [Probe.step,Probe.step,eq _ seen]

theorem returned (path : M.reachesIn t (M.initCfg (pair p (w++[true]))) f)
    (stop : M.halted f) (out : f.output.HasOutput (F (pair p (w++[true]))))
    (same : outside (hidden M p w t) w z)
    (there : ∃ u v, M.reachesIn u (M.initCfg (pair p (z++[true]))) v ∧
      M.halted v ∧ v.output.HasOutput (F (pair p (z++[true])))) :
    F (pair p (z++[true]))=F (pair p (w++[true])) := by
  have matchBits (i : ℕ) (m : Seen M p (w++[true]) t i) :
      (z++[true])[i]?=(w++[true])[i]? := by
    by_cases before : i<w.length
    · rw [List.getElem?_append_left (before.trans_eq same.1.symm),List.getElem?_append_left before]
      exact same.2 i (fun unseen => (Finset.mem_filter.mp unseen).2 m)
    have after := le_of_not_gt before
    rw [List.getElem?_append_right (same.1.trans_le after),List.getElem?_append_right after,same.1]
  have common := simulate path matchBits t le_rfl
  have old : (sim M p).answer (z++[true]) t=some (F (pair p (w++[true]))) :=
    (congrArg (sim M p).out common).trans (at_halt M p path stop out)
  obtain ⟨s,v,r,h,o⟩ := there
  have fresh := at_halt M p r h o
  exact Option.some.inj (((sim M p).frozen fresh (le_max_left s t)).symm.trans
    ((sim M p).frozen old (le_max_right s t)))

/-- No global time bound and no requirement of halting on negative pages. -/
def Finds (M : TM k) (F : Bits → Bits) :=
  ∀ p∈Shore.Q, Bare.Valid p (F p) ∧
    ∃ u v, M.reachesIn u (M.initCfg p) v ∧ M.halted v ∧ v.output.HasOutput (F p)

theorem finds {U : ℕ → ℕ} (h : Honest F) (run : M.ComputesInTime F U) : Finds M F := by
  intro p yes
  obtain ⟨v,u,_,r,b,o⟩ := run p
  exact ⟨h p yes,u,v,r,b,o⟩

theorem few_unseen (test : TestAt A w.length) (even : Twins.parity w=false)
    (program : Finds M F)
    (path : M.reachesIn t (M.initCfg (Cylinder.code A w)) f) (stop : M.halted f)
    (out : f.output.HasOutput (F (Cylinder.code A w))) :
    (hidden M (Cylinder.desc A) w t).card≤2 := by
  by_contra! many
  obtain ⟨v,same,bit,fail⟩ := hole test even many
    (fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1) (F (Cylinder.code A w))
  obtain ⟨⟨d,eq⟩,truth⟩ := test v same.1
  obtain ⟨ok,there⟩ := program _ (truth.mpr bit)
  have r : F (Cylinder.code A v)=F (Cylinder.code A w) :=
    returned (F:=F) (p:=Cylinder.desc A) (w:=w) path stop out same there
  apply fail
  rw [←r,tag A eq,eq]
  exact ok

theorem information (test : TestAt A w.length) (even : Twins.parity w=false)
    (program : Finds M F) (path : M.reachesIn t (M.initCfg (Cylinder.code A w)) f)
    (stop : M.halted f) (out : f.output.HasOutput (F (Cylinder.code A w))) :
    w.length ≤ ((Finset.range w.length).filter
      (Seen M (Cylinder.desc A) (w++[true]) t)).card+2 := by
  have h := few_unseen test even program path stop out
  unfold hidden at h
  have all := Finset.card_filter_add_card_filter_not
    (s:=Finset.range w.length) (p:=Seen M (Cylinder.desc A) (w++[true]) t)
  rw [Finset.card_range] at all
  omega

end
end CoastlineQ.Own.Cube.Hull
#print axioms CoastlineQ.Own.Cube.Hull.few_unseen
#print axioms CoastlineQ.Own.Cube.Hull.information
