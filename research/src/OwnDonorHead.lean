import OwnEnter
import OwnPark
import OwnReach

/-! Each run retains its own input tape. Different positive paddings
share just the letter at the parked read head. Their lengths and
the remainder of the input tapes need not agree. -/
namespace CoastlineQ.Own.DonorHead
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
noncomputable section

private theorem step {M : TM 1} {F : Park.Color M.Q} (law : Park.legal M F)
    {p q : Cfg 1 M.Q} (move : M.step p=some q)
    (valid : F.valid p.state) (free : p.input.read≠Γ.start) :
    F.valid q.state ∧ q.input=p.input := by
  have live := M.state_ne_qhalt_of_step move
  obtain ⟨ok,pass⟩ := law p.state p.input.read (p.work 0).read p.output.read live valid
  have one : (fun i => (p.work i).read) = (fun _ : Fin 1 => (p.work 0).read) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [TM.step,ite_eq_right live] at move
  rw [←Option.some.inj move]
  dsimp only
  rw [one]
  refine ⟨ok,?_⟩
  rw [pass.1]
  exact transitionInput_eq_self free

private theorem retain {M : TM 1} {F : Park.Color M.Q} (law : Park.legal M F)
    {p q : Cfg 1 M.Q} {t : ℕ} (path : M.reachesIn t p q)
    (valid : F.valid p.state) (free : p.input.read≠Γ.start) :
    F.valid q.state ∧ q.input=p.input := by
  induction path with
  | zero => exact ⟨valid,rfl⟩
  | step move _ ih =>
    obtain ⟨next,eq⟩ := step law move valid free
    obtain ⟨last,input⟩ := ih next (by rw [eq];exact free)
    exact ⟨last,input.trans eq⟩

variable {j t : ℕ} (A : TM j) {c : Cfg 1 (machine A).toTM.Q}

theorem input (norm : Reset.marked A) (y : Qualified A)
    (r : (machine A).toTM.reachesIn t (packet A y).cfg c) :
    c.input=(packet A y).cfg.input := by
  have law : Park.legal (machine A).toTM (Park.colors A) :=
    Park.lifted _ (Park.native A) (Park.native_ok A norm)
  have start : (Park.colors A).valid (packet A y).cfg.state := by
    let q := (nativeCompilerCheckpoint A (machine A) (Shore.suffix y.val)).state
    change (Park.lift _ (Park.native A)).valid (Control.code _ q)
    rw [Park.life]
    rfl
  exact (retain law r start (Enter.read A y)).2

theorem head (norm : Reset.marked A) (y : Qualified A)
    (r : (machine A).toTM.reachesIn t (packet A y).cfg c) :
    c.input.head=Park.origin A :=
  (congrArg Tape.head (input A norm y r)).trans (Park.head A y)

private theorem firstZero (d : List Bool) (n : ℕ) (pos : 0<n) (p : Tape) (k : ℕ)
    (atHead : k=d.length+1)
    (same : p = {Tape.init ((d ++ List.replicate n false).map Γ.ofBool) with head:=d.length+1}) :
    p.cells k = Γ.zero := by
  rw [atHead,same]
  change (Tape.init ((d ++ List.replicate n false).map Γ.ofBool)).cells (d.length+1) = Γ.zero
  rw [Tape.init_cells_succ,List.getElem?_map,List.getElem?_append_right le_rfl,Nat.sub_self]
  simp [pos,Γ.ofBool]

theorem zero (x : Qualified A) (hx : 0<x.val) :
    (packet A x).cfg.input.cells (Park.origin A)=Γ.zero :=
  firstZero (encodeDesc (machine A)) x.val hx (packet A x).cfg.input (Park.origin A)
    rfl (Enter.original A x)

theorem shared (norm : Reset.marked A) (x y : Qualified A) (hx : 0<x.val) (hy : 0<y.val)
    (r : (machine A).toTM.reachesIn t (packet A y).cfg c) :
    c.input.cells c.input.head=(packet A x).cfg.input.cells c.input.head := by
  rw [head A norm y r,input A norm y r,zero A y hy,zero A x hx]

theorem large : ∃ N, ∀ x : Qualified A, N≤length A x → 0<x.val := by
  refine ⟨(Shore.page A 0).length+1,?_⟩
  intro x h
  change (Shore.page A 0).length+1 ≤ (Shore.page A x.val).length at h
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad] at h
  omega

end
end CoastlineQ.Own.DonorHead
#print axioms CoastlineQ.Own.DonorHead.head
#print axioms CoastlineQ.Own.DonorHead.shared
#print axioms CoastlineQ.Own.DonorHead.large
