import OwnCubeBitPickFP

/-! Access to the last component of request only. The two named
defects and the fixed page are public. A read-only dialogue can use
one probe. A sequential machine still has to reach the data cell. -/
namespace CoastlineQ.Own.Cube.Implicit
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port (Dialogue)
open scoped Classical
noncomputable section

variable {p x y v w : W} {F R B : W → W}

/-- Exact dependence on the selected challenge coordinate. -/
theorem different_iff (sep : F (pair p y)≠F (pair p x)) :
    bitPick F p x y v≠bitPick F p x y w ↔
      letter v (pivot x y)≠letter w (pivot x y) := by
  unfold bitPick
  generalize letter v (pivot x y)=s
  generalize letter w (pivot x y)=t
  generalize letter x (pivot x y)=d
  cases s <;> cases t <;> cases d <;> simp [sep,Ne.symm sep]

theorem edit_iff (sep : F (pair p y)≠F (pair p x)) {i : ℕ} (l : i<v.length) :
    bitPick F p x y (Edit v i)≠bitPick F p x y v ↔ i=pivot x y := by
  rw [different_iff sep]
  constructor
  · intro e
    exact ((edited l).2.2 _ (fun h => e (congrArg (fun o : Option Bool => o.getD false) h))).symm
  intro e
  rw [←e,letter,letter,Edit,List.getElem?_set,ite_eq_left l]
  simp only [ite_true,Option.getD_some]
  cases v[i]?.getD false <;> decide

def reader (F : W → W) (p x y : W) (r : ℕ) : Dialogue Bool (r+1) 0 :=
  .read (pivot x y) (fun a =>
    .stop (F (pair p (if a.getD false=letter x (pivot x y) then y else x))))

theorem reader_eq (F : W → W) (p x y v : W) (r : ℕ) :
    (reader F p x y r).call v=bitPick F p x y v := rfl

def touches (i : ℕ) (v : W) : {r h : ℕ} → Dialogue Bool r h → Prop
  | _,_,.stop _ => False
  | _,_,.read j next => j=i ∨ touches i v (next v[j]?)
  | _,_,.ask f next => touches i v (next (f v))

theorem address_needed {r h i : ℕ} (d : Dialogue Bool r h) (raw : h=0)
    (same : ∀ j, w[j]?≠v[j]? → j=i) (diff : d.call w≠d.call v) :
    touches i v d := by
  induction d with
  | stop a => exact (diff rfl).elim
  | read k next ih =>
    by_cases eq : k=i
    · exact Or.inl eq
    have common : w[k]?=v[k]? := Classical.byContradiction (fun e => eq (same _ e))
    rw [Dialogue.call,Dialogue.call,Dialogue.run,Dialogue.run,common] at diff
    exact Or.inr (ih _ raw diff)
  | ask => contradiction

def Realizes (F : W → W) (p x y : W) {r : ℕ} (d : Dialogue Bool r 0) :=
  ∀ v : W, v.length=Shore.width p → d.call v=bitPick F p x y v

theorem demanded (sep : F (pair p y)≠F (pair p x))
    (l : pivot x y<Shore.width p)
    {r : ℕ} {d : Dialogue Bool r 0} (ok : Realizes F p x y d)
    (len : v.length=Shore.width p) : touches (pivot x y) v d := by
  have bound := l.trans_eq len.symm
  obtain ⟨size,_,only⟩ := edited bound
  apply address_needed d rfl only
  rw [ok _ (size.trans len),ok v len]
  exact (edit_iff sep bound).mpr rfl

theorem coordinate (left : x∈forcedSet p) (right : y∈forcedSet p) (ne : x≠y) :
    pivot x y<Shore.width p ∧ letter x (pivot x y)≠letter y (pivot x y) := by
  have eq := (member.mp left).1
  obtain ⟨lt,diff⟩ := pivot_good (eq.trans (member.mp right).1.symm) ne
  exact ⟨lt.trans_eq eq,diff⟩

theorem different_codes (f : ForEach F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (left : x∈forcedSet p) (right : y∈forcedSet p) (ne : x≠y) :
    F (pair p y)≠F (pair p x) :=
  separate f ((mandatory_iff valid no).mp (member.mp left))
    ((mandatory_iff valid no).mp (member.mp right)) ne

theorem min_reads (f : ForEach F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (left : x∈forcedSet p) (right : y∈forcedSet p) (ne : x≠y) (r : ℕ) :
    (∃ d : Dialogue Bool r 0, Realizes F p x y d) ↔ 0<r := by
  constructor
  · rintro ⟨d,ok⟩
    have seen := demanded (different_codes f valid no left right ne)
      (coordinate left right ne).1 ok (member.mp left).1
    cases d with
    | stop => exact False.elim seen
    | read => exact Nat.succ_pos _
  intro pos
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact ⟨reader F p x y s,fun _ _ => rfl⟩

/-- Even if another read-only strategy can compute codes of its
own, it cannot satisfy this face with zero reads. The upper bound
is the same reader for every possible core. -/
theorem min_strong (f : ForEach F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (audit : Crossing.contest R) (left : x∈forcedSet p) (right : y∈forcedSet p) (ne : x≠y)
    {T : Finset W} (core : Core p T) (r : ℕ) :
    (∃ d : Dialogue Bool r 0, Orient.Strong p (rest T x y) d.call (defend R p)) ↔ 0<r := by
  constructor
  · rintro ⟨d,ok⟩
    have apart := ((pairFace core left right ne).swap ok).2.2.2.2
    cases d with
    | stop => exact (apart rfl).elim
    | read => exact Nat.succ_pos _
  intro pos
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact ⟨reader F p x y s,all_cores_bit f valid no audit left right ne T core⟩

/-- An actual decision tape reads the chosen physical input
address on every promised challenge. Its head has to get there. -/
theorem physical_bit {k t : ℕ} {M : TM k} {U : ℕ → ℕ} {g : Cfg k M.Q}
    (run : M.ComputesInTime B U)
    (real : ∀ p x y v, B (request p x y v)=bitPick F p x y v)
    (sep : F (pair p y)≠F (pair p x))
    (lx : x.length=Shore.width p) (ly : y.length=Shore.width p) (ne : x≠y)
    (len : v.length=Shore.width p)
    (reach : M.reachesIn t (M.initCfg (request p x y v)) g)
    (halt : M.halted g) (out : g.output.HasOutput (B (request p x y v))) :
    ∃ s<t, ∃ u, M.reachesIn s (M.initCfg (request p x y v)) u ∧
      u.state≠M.qhalt ∧ u.input.head=location p (pivot x y) ∧ u.input.head≤s := by
  have bound := (pivot_good (lx.trans ly.symm) ne).1.trans_eq (lx.trans len.symm)
  have diff : B (request p x y v)≠B (request p x y (Edit v (pivot x y))) := by
    rw [real,real]
    exact Ne.symm ((edit_iff sep bound).mpr rfl)
  obtain ⟨j,m,a⟩ := Inspect.must run diff reach halt out
  let front := delimit x++delimit y
  have e (u : W) : pair x (pair y u)=front++u++[] := by simp [front,pair]
  rw [e,e] at a
  obtain ⟨i,_,eq,changed⟩ := Inspect.inside (edited bound).1.symm a
  rw [(edited bound).2.2 i changed] at eq
  unfold front at eq
  rw [List.length_append,delimit_length,delimit_length,lx,ly] at eq
  obtain ⟨s,l,u,path,live,head,speed⟩ := Inspect.physical (by omega : 0<j) m reach
  exact ⟨s,l,u,path,live,by unfold location;omega,speed⟩

end
end CoastlineQ.Own.Cube.Implicit
#print axioms CoastlineQ.Own.Cube.Implicit.demanded
#print axioms CoastlineQ.Own.Cube.Implicit.min_reads
#print axioms CoastlineQ.Own.Cube.Implicit.min_strong
#print axioms CoastlineQ.Own.Cube.Implicit.physical_bit
