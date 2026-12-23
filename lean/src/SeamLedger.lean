import SeamRows

/-! Actual arithmetic comparison using the public position of the
new control bit. The same coordinate bijection is used on the two
bills and the kernel. -/
namespace KnotRoundTrip.Next.Seam
open Complexity BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Flags (Graph)
open scoped Classical
noncomputable section
variable (G : Graph) (z : W)
open BarrierRoundTrip.Positive.Lap (ledger solved mask)
open Shores (span)
open PNP.KernelTensor (matrix)
open PNP.Replay (Slot)
variable {X Y : W} {f g : W → W}

abbrev Columns (x : W) := Slot (3*span x)

theorem rows (e : X.length=Y.length) (i : Columns X) : ∃ j : Columns Y,
    Positive.Lap.word j=reindex G z (span X) (Positive.Lap.word i) := by
  apply Positive.Lap.onto
  exact (complete G z (show (Positive.Lap.word i).length=3*span X from
    List.length_ofFn)).1.trans (by rw [span,span,e])

def basis (e : X.length=Y.length) : Columns X ≃ Columns Y where
  toFun i := (rows G z e i).choose
  invFun i := (rows G z e.symm i).choose
  left_inv i := by
    apply Positive.Lap.word_inj
    rw [(rows G z e.symm _).choose_spec,(rows G z e _).choose_spec,show span Y=span X by rw [span,span,e]]
    exact (complete G z List.length_ofFn).2
  right_inv i := by
    apply Positive.Lap.word_inj
    rw [(rows G z e _).choose_spec,(rows G z e.symm _).choose_spec,show span X=span Y by rw [span,span,e]]
    exact (complete G z List.length_ofFn).2

theorem renamed (e : X.length=Y.length) {a : W} (m : a.length=span X) :
    reindex G z (span X) (Positive.Lap.ticket X a)=Positive.Lap.ticket Y (perm G z a) := by
  rw [Positive.Lap.ticket,acts (Positive.Lap.width X) m,Positive.Lap.ticket]
  simp only [Positive.Lap.probe,e]

theorem forward_row {u : W} (e : X.length=Y.length)
    (v : ∀ a, Positive.witness X (Positive.Lap.probe X) a →
       Positive.witness Y (Positive.Lap.probe Y) (perm G z a))
    (q : X∈solved f ↔ Y∈solved g) (b : Positive.Lap.chosen f X u) :
    Positive.Lap.chosen g Y (reindex G z (span X) u) := by
  obtain ⟨t,m⟩ := b
  let a := Positive.Lap.mid X u
  have h : Positive.Lap.miss g Y (perm G z a) := ⟨v _ m.1,mt q.mpr m.2⟩
  rw [t,renamed G z e m.1.2.1.1]
  have k := (Positive.Lap.recover h.1.2.1.1).2
  exact ⟨(congrArg (Positive.Lap.ticket _) k).symm,k.symm ▸ h⟩

theorem alignment (e : X.length=Y.length)
    (v : ∀ a, Positive.witness X (Positive.Lap.probe X) a ↔
       Positive.witness Y (Positive.Lap.probe Y) (perm G z a))
    (q : X∈solved f ↔ Y∈solved g) (i : Columns X) :
    i∈mask f X ↔ basis G z e i∈mask g Y := by
  rw [Positive.Lap.in_mask,Positive.Lap.in_mask,
    show Positive.Lap.word (basis G z e i)=_ from (rows G z e i).choose_spec]
  refine ⟨forward_row G z e (fun _ => (v _).mp) q,fun h => ?_⟩
  have r (a) : Positive.witness Y (Positive.Lap.probe Y) a →
       Positive.witness X (Positive.Lap.probe X) (perm G z a) := by
    rw [v,undo G z];exact id
  have t := forward_row G z e.symm r q.symm h
  rw [show span Y=span X by rw [span,span,e],
    (complete G z (show (Positive.Lap.word i).length=3*span X from List.length_ofFn)).2] at t
  exact t

def tensor (e : X.length=Y.length) (f g : W → W) :=
  ∀ a : Weave.Anchored.Rows, Weave.Anchored.Accepts a → ∀ i j : Columns X,
    let u := (ledger f X).run
    let v := (ledger g Y).run
    (matrix a (span X)+u.F-u.Zhat) i j=
      (matrix a (span Y)+v.F-v.Zhat) (basis G z e i) (basis G z e j) ∧
    (u.Zhat-u.F) i j=(v.Zhat-v.F) (basis G z e i) (basis G z e j)

theorem aligned (e : X.length=Y.length)
    (v : ∀ a, Positive.witness X (Positive.Lap.probe X) a ↔
       Positive.witness Y (Positive.Lap.probe Y) (perm G z a))
    (q : X∈solved f ↔ Y∈solved g) : tensor G z e f g := by
  intro a h i j
  have u := Positive.Lap.settle f X
  have w := Positive.Lap.settle g Y
  dsimp only
  rw [PNP.KernelTensor.matrix_eq h,PNP.KernelTensor.matrix_eq h,u.2.1,w.2.1,
    u.2.2.1,w.2.2.1]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply,Matrix.zero_apply,
    LapPrice.diagonalOn,Matrix.of_apply,(basis G z e).injective.eq_iff,←alignment G z e v q i,and_self]

theorem bills (G : Graph) (w : W) :
    let z := board w
    let X := text G false z
    let Y := text G true z
    ∃ e : X.length=Y.length, tensor G z e Positive.self Positive.self ∧
      tensor G z e (Spot.Ordered.reply Spot.Ordered.crown) (Spot.Ordered.reply Spot.Ordered.crown) ∧
      Tickets.rank X=Tickets.rank Y := by
  let X := text G false (board w)
  let Y := text G true (board w)
  have e : X.length=Y.length := (identical _ _ _).trans (identical _ _ _).symm
  have no (v : W) : v∉solved Positive.self := mt (Positive.self_test _ _).mp (Positive.Lap.outside v)
  have t (d) : text G d (board w)∈solved (Spot.Ordered.reply Spot.Ordered.crown) :=
    (runs.2.1.2 _ ⟨G,d,w,rfl⟩ _ ((Positive.Lap.probe_yes _).mpr (present _ _ _))).1
  have rel := at_probe G false (board w)
  have q := iff_of_false (no X) (no Y)
  refine ⟨e,aligned G (board w) e rel q,aligned G (board w) e rel (iff_of_true (t _) (t _)),?_⟩
  change Tickets.rank X=Tickets.rank Y
  rw [Tickets.rank,Tickets.rank,←Positive.Lap.counts,←Positive.Lap.counts]
  exact Finset.card_bij' (fun i _ => basis G (board w) e i) (fun i _ => (basis G (board w) e).symm i)
    (fun i h => (alignment G (board w) e rel q i).mp h)
    (fun j h => (alignment G (board w) e rel q _).mpr (by rwa [Equiv.apply_symm_apply]))
    (fun _ _ => (basis G (board w) e).symm_apply_apply _) (fun _ _ => (basis G (board w) e).apply_symm_apply _)

end
end KnotRoundTrip.Next.Seam
