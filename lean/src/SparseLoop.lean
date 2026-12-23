import SparseKey

/-! The single uniform FP step tracks a bounded orbit of the actual
finite code. A tape head moves by at most one per tick. No assumption
of locality of the acceptance bit is made. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT 
open BarrierRoundTrip.OracleCompile (Job Code)
open scoped Classical
noncomputable section
variable {r k : ℕ}

def update (C : Code r k) (A : BooleanOracle) (x : Config r k) :=
  C.advance x (A x.query.oracleQuery)
def path (C : Code r k) (A : BooleanOracle) (z : W) (t : ℕ) :=
  (update C A)^[t] (OracleCfg.init C.start z)

theorem bit_time (C : Code r k) (A : BooleanOracle) {d} {x : Config r k}
    (h : inRange d x) : inRange (d+1) (update C A x) := by
  have g (t : Tape) (a : Dir3) (b : Γw) (p : t.head<d) :
      (t.writeAndMove b.toΓ a).head<d+1 :=
    lt_of_le_of_lt (Tape.head_writeAndMove_le _ _ _) (Nat.succ_lt_succ p)
  have t : inRange (d+1) x := ⟨h.1.trans_le (Nat.le_succ d),
    h.2.1.trans_le (Nat.le_succ d),h.2.2.1.trans_le (Nat.le_succ d),
    fun i => (h.2.2.2 i).trans_le (Nat.le_succ d)⟩
  rw [update,BarrierRoundTrip.OracleCompile.Code.advance]
  split
  · exact t
  split
  · exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩
  exact ⟨lt_of_le_of_lt (Tape.head_move_le _ _) (Nat.succ_lt_succ h.1),
    g _ _ _ h.2.1,g _ _ _ h.2.2.1,fun i => g _ _ _ (h.2.2.2 _)⟩

theorem at_time (C : Code r k) (A : BooleanOracle) (z : W) (t : ℕ) :
    inRange (t+1) (path C A z t) := by
  induction t with
  | zero => exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,Nat.zero_lt_succ _,fun _ => Nat.zero_lt_succ _⟩
  | succ n h =>
    rw [path,Function.iterate_succ_apply']
    exact bit_time _ _ h

theorem enough (C : Code r k) (A : BooleanOracle) (z : W) {t d : ℕ} (l : t<d) :
    inRange d (path C A z t) := by
  have h := at_time C A z t
  exact ⟨h.1.trans_le l,h.2.1.trans_le l,h.2.2.1.trans_le l,
    fun i => (h.2.2.2 i).trans_le l⟩

structure Room (r k : ℕ) where
  note : W
  width : ℕ
  state : Config r k
  ok : inRange width state

def packAt (p : W) (d : ℕ) (q : Config r k) := pair p (frame d q)
def name (x : Room r k) := packAt x.note x.width x.state
def evolve (C : Code r k) (A : W → BooleanOracle) (x : Room r k) :=
  packAt x.note x.width (update C (A x.note) x.state)

theorem micro (C : Code r k) {A : W → BooleanOracle} (h : permitted A) :
    ∃ F∈FP, ∀ (p : W) (d : ℕ) (x : Config r k), inRange d x →
      F (packAt p d x)=packAt p d (update C (A p) x) := by
  have u : emits name (fun x : Room r k => pair x.note (frame x.width x.state)) := source _
  have t : Named name Room.width (@Room.state r k) := packaged.mp u.right
  have y := one_step C t u.left h Room.ok
  obtain ⟨F,v,c⟩ := u.left.pair (packaged.mpr y)
  exact ⟨_,v,fun p d x m => c ⟨p,d,x,m⟩⟩

theorem iteration (C : Code r k) {A : W → BooleanOracle} (h : permitted A) :
    ∃ F∈FP, ∀ (p z : W) (d t : ℕ), t≤d →
      F^[t] (packAt p d (OracleCfg.init C.start z : Config r k))=
      packAt p d (path C (A p) z t) := by
  obtain ⟨F,f,m⟩ := micro C h
  refine ⟨_,f,fun p z d t l => ?_⟩
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega),m p d _ (enough _ _ _ l)]
    unfold path;rw [Function.iterate_succ_apply']

end
end KnotRoundTrip.Next.Sparse
