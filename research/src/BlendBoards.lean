import BlendText
import BlendMerge

/-! Translate two actual 3-CNF strings to one parked packet.
Each half, their meet and their join fit the original limit
and have exactly the same bill. A row fails in the join exactly
when the same assignment passes both expanded boards. -/
namespace KnotRoundTrip.Next.Shore.Blend
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant (Packet)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Pick (desc page arity)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF} {C : RawCircuit}
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open Pick (checkList clockBit reading satisfies bit stream)
variable {f g : ℕ → Pick.Block} {a d : BoolFormula} {l h : Bool}

variable {ψ : CNF}
def scale (x y : Bits) := x.length+y.length
def table (x y : Bits) := circuit (stream x) (stream y) (scale x y)
def showBits (x y : Bits) (l h : Bool) := (table x y l h).encode
def setAt (x y : Bits) (l h : Bool) := pair (Pick.page (scale x y)) (showBits x y l h)
def safe (x y : Bits) (l h : Bool) := Pick.honest (scale x y) (showBits x y l h)
theorem typed (x y : Bits) :
    Pick.bounded (stream x) (scale x y) (scale x y) ∧
    Pick.bounded (stream y) (scale x y) (scale x y) :=
  ⟨fun j e k q => (Pick.ranges x _ j e k q).trans (Nat.le_add_right _ _),
    fun j e k q => (Pick.ranges y _ j e k q).trans (Nat.le_add_left _ _)⟩

theorem regular {X Y : Bits → Bits} (f : X∈FP) (g : Y∈FP) (l h : Bool) :
    (fun p => setAt (X p) (Y p) l h)∈FP := by
  have u := Cobham.appendFn_mem_FP f g
  have d : UnaryFn (fun p => scale (X p) (Y p)) :=
    (UnaryFn.length f).add (UnaryFn.length g)
  have k : (fun p => Pick.page (scale (X p) (Y p)))∈FP :=
    mem_FP_of_eq (mem_FP_comp u Pick.stamped) fun _ => congrArg Pick.page (List.length_append)
  exact mem_FP_pair k (fast f g d l h)
theorem printed (x y : Bits) :
    let n := scale x y
    let A := table x y
    Pick.page n∈Shore.Q ∧
    (∀ l h, (A l h).WellFormed (Coast.Native.width (arity n)) ∧
      Pick.fit n (showBits x y l h) ∧
      (showBits x y l h).length=(showBits x y true true).length ∧
      ((l && h)=false → safe x y l h)) ∧
    unionAt n (A true false) (A false true) (A true true) ∧
    meetAt n (A true false) (A false true) (A false false) := by
  obtain ⟨a,b⟩ := typed x y
  refine ⟨Pick.admits _,fun l h => ?_,merge a b⟩
  have t := printing a b l h
  exact ⟨t.1,t.2.1,same_cost _ _ _ _ _ _ _,individual a b⟩

theorem sends (a : Bits) (u : a.length<arity n) :
    ∃ t<deadline (desc n), reading (arity n) t=a++List.replicate (arity n-1-a.length) false := by
  let y := a++List.replicate (arity n-1-a.length) false
  have l : y.length=arity n-1 := by simp [y];omega
  have b := Nat.fromBits_lt_pow_length y
  rw [l] at b
  refine ⟨Nat.fromBits y,b,?_⟩
  have w : (false::y).length=arity n := by rw [List.length_cons,l];omega
  have r := Nat.toBits_fromBits (false::y)
  rw [w,Nat.fromBits,ite_eq_right (by decide : ¬false=true),Nat.zero_mul,Nat.zero_add] at r
  rw [reading,r]
  rfl

theorem identifies (a : φ.Is3CNF) (b : ψ.Is3CNF) (t : ℕ) :
    let n := scale φ.encode ψ.encode
    satisfies (stream φ.encode) n (reading (arity n) t) ∧
      satisfies (stream ψ.encode) n (reading (arity n) t) ↔
    CNF.eval (reading (arity n) t) (φ++ψ)=true := by
  dsimp only
  unfold scale
  rw [Pick.read_all a ((Pick.sufficient _).trans (Nat.le_add_right _ _)),
    Pick.read_all b ((Pick.sufficient _).trans (Nat.le_add_left _ _)),CNF.eval_append,Bool.and_eq_true]

theorem coincidence (a : φ.Is3CNF) (b : ψ.Is3CNF) :
    ¬safe φ.encode ψ.encode true true ↔ (φ++ψ).Satisfiable := by
  let n := scale φ.encode ψ.encode
  obtain ⟨u,v⟩ := typed φ.encode ψ.encode
  refine (joined u v).trans ?_
  constructor
  · rintro ⟨t,_,q⟩
    exact ⟨_,(identifies a b t).mp q⟩
  intro sat
  obtain ⟨x,l,t⟩ := (CNF.satisfiable_iff_short_witness _).mp sat
  have k := CNF.maxVar_le_encode_length (φ++ψ)
  rw [CNF.encode_append,List.length_append] at k
  have h := Pick.room n
  have m : x.length<arity n := by unfold n scale at h ⊢;omega
  obtain ⟨j,e,d⟩ := sends x m
  refine ⟨j,e,(identifies a b j).mpr ?_⟩
  change CNF.eval (reading (arity n) j) _=true
  rw [d,CNF.eval_append_replicate_false,t]

theorem simultaneous (a : φ.Is3CNF) (b : ψ.Is3CNF) (r : Bits) :
    let n := scale φ.encode ψ.encode
    rawTest (Pick.page n) (showBits φ.encode ψ.encode true true) r≠[true] ↔
      ∃ t, gate n r t ∧ CNF.eval (reading (arity n) t) (φ++ψ)=true := by
  obtain ⟨u,v⟩ := typed φ.encode ψ.encode
  exact (rows u v _).trans (exists_congr fun t => and_congr_right fun _ => identifies a b t)

end
end KnotRoundTrip.Next.Shore.Blend
