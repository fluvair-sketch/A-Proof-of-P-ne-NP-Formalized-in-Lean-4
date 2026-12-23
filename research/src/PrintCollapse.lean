import PrintTable
import TallyRamsey

/-! The old problem and the size of a printable cover play
different roles. When the old classes agree, a polynomial cover
lets a deterministic machine collect a whole query table first. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section
open OracleControl (det nondet Spec accepts size ceiling local_test)
open Tally (first first_fp)
open BatchRead (values)
open Sparse (sep)
variable {R S : Language} {q : W → ℕ} {g f : W → W}

def translated (g : W → W) (D : Spec) : Language := {z | accepts (table g z) D (first z)}
def checks (g : W → W) (D : Spec) : Language :=
  {u | D.lo.eval (first (pairFst u)).length≤(pairSnd u).length ∧
    (pairSnd u).length≤D.hi.eval (first (pairFst u)).length ∧
    test D.verifier (table g (pairFst u)) (Tally.data D u)=true}

theorem checking (p : g∈FP) (D : Spec) : checks g D∈P := by
  have q (a : Polynomial ℕ) :
      UnaryFn (fun z => a.eval (first (pairFst z)).length) :=
    (UnaryFn.length (polyRulerFn_mem_FP a (mem_FP_comp pairFst_mem_FP first_fp))).of_eq
      (fun _ => polyRuler_length _ _)
  have y := UnaryFn.length pairSnd_mem_FP
  exact FPPred.mem_P ((FPPred.le (q D.lo) y).and ((FPPred.le y (q D.hi)).and
    (Sparse.observed (permitted p) D.verifier pairFst_mem_FP (Tally.data_fp D))))

theorem in_np (p : g∈FP) (D : Spec) : translated g D∈NP := by
  apply mem_NP_of_poly_witness D.hi (checking p D)
  · intro x y h
    have t := h.2.1
    rw [pairFst_pair,pairSnd_pair] at t
    exact t.trans (OracleControl.mono D.hi (Tally.width x))
  intro z
  simp only [checks,translated,accepts,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,Tally.data]

theorem accurate (c : covers R q f) (u : UnaryFn q) (p : S⊆R) (D : Spec) (x : W) :
    let v := padded (volume D (amount u))
    let k := query D (amount u) f
    values (oracle S) v k x∈translated k D ↔ accepts (oracle S) D x := by
  let v := padded (volume D (amount u))
  let k := query D (amount u) f
  let z := values (oracle S) v k x
  have a : first z=x := by
    rw [first,show Tally.column 0 z=v x from BatchRead.column0 _ _ _ _]
    exact pairFst_pair _ _
  have all (w : W) (t : w.length≤size D x) : table k z w = oracle S w :=
    complete x w S (fun e => listed_at D u c x w (p e) t)
  change accepts (table k z) D (first z) ↔ _
  rw [a]
  apply exists_congr
  intro w
  apply and_congr_right;intro _
  apply and_congr_right;intro h
  rw [local_test (A:=table k z) (B:=oracle S) (j:=D.verifier)
    (z:=D.pre.val (pair x w)) (fun y r => all y (r.le.trans (ceiling h)))]

theorem closed (e : P=NP) (c : listed R) (p : S⊆R) :
    det (oracle S)=nondet (oracle S) := by
  refine Set.Subset.antisymm (OracleControl.subset _) ?_
  intro L h
  obtain ⟨D,d⟩ := OracleControl.compiles h
  obtain ⟨q,u,f,a,b⟩ := c
  let v := padded (volume D (amount u))
  let k := query D (amount u) f
  have g : k∈FP := query_fp _ _ a
  have l : translated k D∈P := e.symm ▸ in_np g _
  have r := BatchRead.ready (oracle S) (padded_fp (volume_fp D (amount u))) g l
  have eq : {x | values (oracle S) v k x∈translated k D}=L :=
    Set.ext fun x => (accurate b u p D x).trans (d _)
  rw [←eq];exact r

theorem hardness {R : Language} (h : ¬listed R) :
    ∃ H⊆R, H.Infinite ∧ thin H ∧ ∀ A : Language, A.Infinite → Sparse.small A H →
      target A∈nondet (oracle A) ∧ target A∉det (oracle A) ∧ sep A := by
  obtain ⟨H,a,b,c,t⟩ := produce h
  refine ⟨H,a,b,c,fun A l s => ?_⟩
  have pos := positive A
  have no := (t A l s).2
  exact ⟨pos,no,fun e => no (show target A∈det (oracle A) by rw [e];exact pos)⟩

theorem criterion (r : R.Infinite) :
    (∀ S⊆R, S.Infinite → det (oracle S)=nondet (oracle S)) ↔ P=NP ∧ listed R := by
  refine ⟨fun h => ?_,fun ⟨e,a⟩ _ p _ => closed e a p⟩
  have e := Tally.spectrum.2.2.2.2.mpr ⟨R,r,h⟩
  refine ⟨e,(characterization R).mpr ?_⟩
  intro S p g
  rw [h S p g];exact positive S

theorem cone (r : R.Infinite) :
    (∃ H⊆R, H.Infinite ∧ ∀ S⊆H, S.Infinite → sep S) ↔ P≠NP ∨ ¬listed R := by
  constructor
  · rintro ⟨H,a,b,c⟩
    by_contra! x
    exact c H Set.Subset.rfl b (closed x.1 x.2 a)
  rintro (e|p)
  · obtain ⟨H,a,b,c⟩ := (Sparse.converse e).1 R r
    exact ⟨H,a,b,fun _ t _ => c _ ⟨0,fun w h _ => t h⟩⟩
  obtain ⟨H,a,b,_,c⟩ := hardness p
  exact ⟨H,a,b,fun _ t z => (c _ z ⟨0,fun _ u _ => t u⟩).2.2⟩

end
end KnotRoundTrip.Next.Printability
