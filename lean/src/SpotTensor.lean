import SpotBasis

/-! The SAME reindexing matches the actual diagonal kernel and the
replacement on both bills. This is an entry-by-entry comparison. No
claim that ranks or scalar prices alone identify the geometry. -/
namespace KnotRoundTrip.Next.Spot.Basis
open Complexity Complexity.SAT BarrierRoundTrip
open PNP.Replay (Slot)
open PNP.KernelTensor (matrix)
open Positive.Lap (ticket mid word mask ledger chosen miss)
open Shores (span)
open Stars (W)
open scoped Classical
noncomputable section
variable {f g : W → W} {s : Bool} {z : W}

theorem readdress {x y a : W} {d : Bool} (length : x.length=y.length)
    (ok : ∀ b, miss f x b → miss g y (permute d b)) (t : chosen f x a) :
    chosen g y (act d (span x) a) := by
  obtain ⟨e,u⟩ := t
  let b := mid x a
  have m := u.1.2.1.1
  have p := ok _ u
  have h := p.1.2.1.1
  have w := (Positive.Lap.recover h).2
  change chosen g y (act d (span x) a)
  rw [e,tickets d length m]
  exact ⟨(congrArg (ticket y) w).symm,w.symm ▸ p⟩

def rewire (s : Bool) (z : W) :=
  change s (aligned s z).symm

theorem inside (a : emit s z∈Positive.Lap.solved f ↔ text z∈Positive.Lap.solved g)
    (i : Slot (3*span (emit s z))) :
    i∈mask f (emit s z) ↔ rewire s z i∈mask g (text z) := by
  have e (b : W) : miss f (emit s z) b ↔ miss g (text z) (permute s b) :=
    and_congr (probe_change _ _ _).symm (not_congr a)
  rw [Positive.Lap.in_mask,Positive.Lap.in_mask]
  change _ ↔ chosen g (text z) (word (atIndex s (aligned s z).symm i))
  rw [coord]
  refine ⟨readdress (unchanged s z) (fun b => (e b).mp),?_⟩
  intro h
  have inv (b : W) : miss g (text z) b → miss f (emit s z) (permute s b) := by
    rw [e,(properties s b).2.2.2];exact id
  have u := readdress (unchanged s z).symm inv h
  rw [aligned s z,(law s _ (show (word i).length=3*span (emit s z) from List.length_ofFn)).2] at u
  exact u

theorem original {a : Weave.Anchored.Rows} (t : Weave.Anchored.Accepts a)
    (s : Bool) (z : W) (i j : Slot (3*span (emit s z))) :
    matrix a (span (emit s z)) i j =
      matrix a (span (text z)) (rewire s z i) (rewire s z j) := by
  rw [PNP.KernelTensor.matrix_eq t,PNP.KernelTensor.matrix_eq t]
  simp only [Matrix.one_apply,(rewire s z).injective.eq_iff]

theorem entries (a : emit s z∈Positive.Lap.solved f ↔ text z∈Positive.Lap.solved g)
    (i j : Slot (3*span (emit s z))) :
    let p := (ledger f (emit s z)).run
    let q := (ledger g (text z)).run
    let l := rewire s z i
    let r := rewire s z j
    p.F i j=q.F l r ∧ p.Zhat i j=q.Zhat l r := by
  have t := Positive.Lap.settle f (emit s z)
  have u := Positive.Lap.settle g (text z)
  dsimp only
  rw [t.2.1,u.2.1,t.2.2.1,u.2.2.1]
  simp only [Matrix.zero_apply,LapPrice.diagonalOn,Matrix.of_apply,
    (rewire s z).injective.eq_iff,←inside a i,and_self]

theorem same_tensor {a : Weave.Anchored.Rows} (t : Weave.Anchored.Accepts a)
    (ans : emit s z∈Positive.Lap.solved f ↔ text z∈Positive.Lap.solved g)
    (i j : Slot (3*span (emit s z))) :
    let p := (ledger f (emit s z)).run
    let q := (ledger g (text z)).run
    let l := rewire s z i
    let r := rewire s z j
    (matrix a (span (emit s z))+p.F-p.Zhat) i j=
      (matrix a (span (text z))+q.F-q.Zhat) l r ∧
    (p.Zhat-p.F) i j=(q.Zhat-q.F) l r := by
  dsimp only
  obtain ⟨u,v⟩ := entries ans i j
  simp only [Matrix.sub_apply,Matrix.add_apply,u,v,original t s z i j,and_self]

end
end KnotRoundTrip.Next.Spot.Basis
