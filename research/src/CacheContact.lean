import CacheReset

/-! One actual information acquisition. Compare the complete
configuration except for as-yet unread cells of the read-only
input. No space or time past the first copy is free. -/
namespace KnotRoundTrip.Next.Cache
open Complexity
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)

variable {x y : W} {i t : ℕ}
def memory (c : State M) := (c.state,c.input.head,c.work,c.output)
def atBit (c : State M) (i : ℕ) := (c.work (Fin.last k)).cells (i+1)

structure Cut (x y : W) (i : ℕ) : Prop where
  length : x.length=y.length
  before : x.take i=y.take i
  lt : i<x.length
  distinct : x[i]?≠y[i]?

theorem takes (h : Cut x y i) (p : t≤ i) : x.take t=y.take t := by
  have q := congrArg (List.take t) h.before
  simpa only [List.take_take,Nat.min_eq_left p] using q

theorem observed (h : Cut x y i) (u : t≤ i+1) {c d : State M}
    (l : (machine M).reachesIn t ((machine M).initCfg x) c)
    (r : (machine M).reachesIn t ((machine M).initCfg y) d) :
    memory M c=memory M d ∧ (t < i+1 → c.input.read=d.input.read) := by
  have m := h.lt
  have k := h.length
  cases t with
  | zero =>
    rw [TM.reachesIn_right_unique l .zero,TM.reachesIn_right_unique r .zero]
    exact ⟨rfl,fun _ => rfl⟩
  | succ t =>
    rw [TM.reachesIn_right_unique l (upto M x (by omega)),
        TM.reachesIn_right_unique r (upto M y (by omega))]
    constructor
    · simp only [memory,loading,atHead,takes h (show t≤ i by omega)]
    intro e
    change (atHead x (t+1)).read=(atHead y (t+1)).read
    rw [read_here _ (by omega),read_here _ (by omega)]
    have q := congrArg (fun w => w[t]?) h.before
    simp only [List.getElem?_take,ite_eq_left (show t < i by omega)] at q
    simp only [List.getElem?_eq_getElem (show t<x.length by omega),
      List.getElem?_eq_getElem (show t<y.length by omega),Option.some_inj] at q
    rw [q]

theorem prefix_bit (h : i<t) (x : W) (p : t≤x.length) :
    atBit M (loading M x t) i=Γ.ofBool (x[i]'(h.trans_le p)) := by
  have e : i<(x.take t).length := by simp;omega
  change (line _ _ (Fin.last _)).cells _ = _
  rw [last]
  exact (Tape.init_ofBool_cells_lt _ _ e).trans (congrArg Γ.ofBool List.getElem_take)

theorem persistent (l : i<x.length) (p : i+2≤t) {c : State M}
    (r : (machine M).reachesIn t ((machine M).initCfg x) c) :
    atBit M c i=Γ.ofBool x[i] := by
  by_cases g : x.length+1≤t
  · rw [atBit,(after M r g).2];exact Tape.init_ofBool_cells_lt _ _ _
  cases t
  · omega
  rename_i t
  rw [TM.reachesIn_right_unique r (upto M x (by omega))]
  exact prefix_bit M (by omega) x (by omega)

structure Acquisition (x : W) (i : ℕ) (b : Bool) : Prop where
  present : x[i]?=some b
  reaches : (machine M).reachesIn (i+1) ((machine M).initCfg x) (loading M x i)
  before : (loading M x i).input.read=Γ.ofBool b
  step : (machine M).step (loading M x i)=some (loading M x (i+1))
  after : atBit M (loading M x (i+1)) i=Γ.ofBool b
  kept : ∀ t, i+2≤t → ∀ c, (machine M).reachesIn t ((machine M).initCfg x) c →
    atBit M c i=Γ.ofBool b

theorem store (x : W) (l : i<x.length) : Acquisition M x i x[i] :=
  ⟨List.getElem?_eq_getElem _,upto _ _ l.le,read_here x l,write M x l,
    prefix_bit M (Nat.lt_succ_self i) x l,fun _ p _ r => persistent M l p r⟩

theorem contact (h : Cut x y i) :
    (∀ t≤ i+1, ∀ c d, (machine M).reachesIn t ((machine M).initCfg x) c →
      (machine M).reachesIn t ((machine M).initCfg y) d →
      memory M c=memory M d ∧ (t < i+1 → c.input.read=d.input.read)) ∧
    ∃ b, Acquisition M x i b ∧ Acquisition M y i (!b) ∧
      memory M (loading M x (i+1))≠memory M (loading M y (i+1)) := by
  have l := h.lt
  have r := l.trans_eq h.length
  have p := store M x l
  have q := store M y r
  have e : x[i]≠y[i] := fun t => h.distinct (p.present.trans ((congrArg some t).trans q.present.symm))
  have opposite : (!x[i])=y[i] := by revert e;generalize x[i]=v;generalize y[i]=u;decide +revert
  refine ⟨fun _ t _ _ u v => observed M h t u v,x[i],p,opposite.symm ▸ q,fun k => ?_⟩
  have u := congrArg (fun t => (t.2.2.1 (Fin.last _)).cells (i+1)) k
  change atBit M (loading M x (i+1)) i=atBit M (loading M y (i+1)) i at u
  rw [p.after,q.after] at u
  revert e u
  generalize x[i]=v
  generalize y[i]=u
  decide +revert
end
end KnotRoundTrip.Next.Cache
