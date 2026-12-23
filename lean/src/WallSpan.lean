import WallRing

/-! The physical input is exactly the public y=(F,11), and has no
additional hint. At least 64 k^4 different cuts are available in
the same constant central interval for every pair of data tables. -/
namespace Elevator.Wall
open Complexity Complexity.SAT BarrierRoundTrip
open KnotRoundTrip.Next PNP.ClockBridge
open scoped Classical
noncomputable section

def baseSize (k : ℕ) := 210+(Inside.span k+60*(5*k^3+16*k+4))
def N (k : ℕ) := 2*(baseSize k+(14+2*Static.pad (baseSize k) 2))+4
def originCut (k : ℕ) := 2*(210+(Inside.ruler k+60*(k^3*2)))
def wall (k : ℕ) (i : Fin (Inside.cuts k)) : ℤ := ↑(originCut k+i.val)
variable {k : ℕ}
def left (u : Inside.Data k) := doubleBits (lock.encode ++ Floor.lift (Inside.left u))
def right (v : Inside.Data k) := pair
  (Floor.lift (Inside.half v) ++ (Static.finish 2 (baseSize k)).encode) [true,true]

theorem constant_width (u v : Inside.Data k) :
    (body (src u v)).encode.length=baseSize k := by
  have e : (src u v).encode.length=Inside.span k := Inside.dimension _ _
  have num : (src u v).length=5*k^3+16*k+4 := Inside.number _ _
  rw [body_width (φ:=src u v) (Inside.exact3 u v),e,num];rfl

theorem dimension (u v : Inside.Data k) : (input u v).length=N k := by
  rw [input,board,pair_length,length,constant_width,N]
  simp only [List.length_cons,List.length_nil]

theorem bounds (k : ℕ) (pos : 0<k) :
    64*k^4≤N k ∧ N k≤28000*k^4 := by
  have e := Inside.maximum k pos
  have p := (Inside.gap k).1
  have a := Static.pad_bound (baseSize k) 2
  have g := Nat.lt_size_self (Static.target (baseSize k) 2)
  rw [Nat.pow_succ 2 (Nat.size (Static.target (baseSize k) 2))] at a
  have t : k ≤ k^4 := Nat.le_self_pow (by decide) _
  have t3 := Nat.pow_le_pow_right pos (by decide : 3≤4)
  have t4 : 0<k^4 := Nat.pow_pos pos
  unfold N Static.pad
  rw [Nat.pow_succ 2 (Nat.size (Static.target (baseSize k) 2))]
  unfold baseSize Static.target at *
  unfold Inside.cuts at p
  unfold Inside.total at e
  unfold Inside.span at *
  omega

theorem structure_word (u v : Inside.Data k) :
    input u v = left u ++ (Floor.gapCode k ++ right v) := by
  rw [input,board,complete,CNF.encode_append,constant_width,body,CNF.encode_append,
    src,Inside.formula,CNF.mapVar_append,CNF.mapVar_append,CNF.encode_append,CNF.encode_append]
  have db (a b : W) : doubleBits (a++b)=doubleBits a++doubleBits b := by
    simp only [doubleBits,List.flatMap_append]
  simp only [left,right,Floor.gapCode,Floor.lift,Tape.split,db,List.append_assoc]

theorem left_len (u : Inside.Data k) : (left u).length = originCut k := by
  have typed : (Inside.left u).Is3CNF :=
    fun c p => Inside.exact3 u u c (List.mem_append_left _ p)
  rw [left,doubleBits_length,List.length_append,fixed,Floor.lift,Floor.shift_length _ typed,
    Inside.Direct.left_len,Inside.left,Inside.count_data]
  rfl

theorem once (k : ℕ) : Function.Injective (wall k) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (Int.ofNat_inj.mp h))

theorem paste (P : OneHead) (u v : Inside.Data k) (i : Fin (Inside.cuts k)) :
    Tape.Mix P (wall k i) true (P.start (input u u)) (P.start (input v v)) (P.start (input u v)) := by
  rw [structure_word,structure_word,structure_word]
  apply Floor.mix_tape P (left u) (left v) (Floor.gapCode k) (right u) (right v) (originCut k+i.val)
  · rw [left_len,left_len]
  · rw [left_len];omega
  · rw [List.length_append,left_len];exact Nat.add_le_add_left (i.isLt.le.trans (Floor.span_gap _)) _

end
end Elevator.Wall
#print axioms Elevator.Wall.dimension
#print axioms Elevator.Wall.bounds
#print axioms Elevator.Wall.paste
