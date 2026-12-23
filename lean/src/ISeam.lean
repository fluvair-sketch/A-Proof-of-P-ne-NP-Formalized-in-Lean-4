import ICopy
import DDirect

/-! One copy of the cube. All separations are internal to the
printed formula. The suffix can be a literal query, a paid address
or any fixed word selected independently of u,v at the given size. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT BarrierRoundTrip
open PNP.ClockBridge PNP.TriangleSimulation
open Inside (Data left half center cuts ruler span)
open Ports (Bits tile)
open scoped Classical
noncomputable section
variable {k : ℕ}
def size (k : ℕ) := 352+(span k+60*(5*k^3+16*k+4)+(align (span k)).encode.length)
def data (u v : Data k) := print (Inside.source u v)
def overall (k : ℕ) := 4*size k+8
def inquiry (k : ℕ) := 2*size k+10
def frame (k : ℕ) := 2*(352+(ruler k+60*(k^3*2)))
def boundary (k : ℕ) (i : Fin (cuts k)) : ℤ := ↑(frame k+i.val)
def lift (φ : CNF) := (φ.mapVar (·+10)).encode
def leftCode (u : Data k) := doubleBits (panel.encode ++ lift (left u))
def gapCode (k : ℕ) := doubleBits (lift (center k))
def rightCode (v : Data k) (t : Bits) :=
  Complexity.pair (lift (half v) ++ (align (span k)).encode) t
def tested (t : Bits) (u v : Data k) := Complexity.pair (data u v) t

theorem dim (u v : Data k) : (data u v).length=size k := by
  rw [data,built (show Inside.source u v=(Inside.formula u v).encode from rfl),
    space _ (Inside.exact3 _ _),Inside.number]
  have e : (Inside.formula u v).encode.length=span k := Inside.dimension u v
  rw [e];rfl

theorem bounds (k : ℕ) (pos : 0<k) :
    cuts k ≤ inquiry k ∧ inquiry k≤overall k ∧ overall k≤14300*k^4 := by
  have raw := Inside.maximum k pos
  have mid := (Inside.gap k).1
  have cap := tail_len (span k)
  have rest : (align (span k)).encode.length≤14 := by rw [cap];split <;> omega
  have d : k≤k^4 := Nat.le_self_pow (by decide) _
  have g := Nat.pow_le_pow_right pos (by decide : 3≤4)
  have y : 0<k^4 := Nat.pow_pos pos
  unfold overall inquiry size
  unfold Inside.total at raw
  unfold span at *
  omega

theorem once (k : ℕ) : Function.Injective (boundary k) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (Int.ofNat_inj.mp h))

theorem left_size (u : Data k) : (leftCode u).length=frame k := by
  have fit : (left u).Is3CNF := by
    intro c m
    exact Inside.exact3 u u c (List.mem_append_left _ m)
  rw [leftCode,doubleBits_length,List.length_append,panel_length,lift,shift_length _ fit,
    Inside.Direct.left_len,Inside.left,Inside.count_data];rfl

theorem span_gap (k : ℕ) : cuts k≤(gapCode k).length := by
  let f : Data k := fun _ => false
  have h : (center k).Is3CNF := by
    intro c m
    exact Inside.exact3 f f c (List.mem_append_right _ (List.mem_append_left _ m))
  rw [gapCode,doubleBits_length,lift,shift_length _ h]
  have p := (Inside.gap k).1;omega

theorem pieces (u v : Data k) (t : Bits) :
    tested t u v=leftCode u++(gapCode k++rightCode v t) := by
  have n : (Inside.formula u v).encode.length=span k := Inside.dimension u v
  rw [tested,data,built (show Inside.source u v=(Inside.formula u v).encode from rfl),
    board,n,Inside.formula,CNF.mapVar_append,CNF.mapVar_append,
    CNF.encode_append,CNF.encode_append,CNF.encode_append,CNF.encode_append]
  have dbl (a b : Bits) : doubleBits (a++b)=doubleBits a++doubleBits b := by
    simp only [doubleBits,List.flatMap_append]
  simp only [leftCode,gapCode,rightCode,lift,dbl,List.append_assoc,Tape.split]

theorem mix_tape (P : OneHead) (a b c r s : Bits) (j : ℕ)
    (eq : a.length=b.length) (lo : a.length≤j) (hi : j≤(a++c).length) :
    Tape.Mix P j true (P.start (a++(c++r))) (P.start (b++(c++s))) (P.start (a++(c++s))) := by
  have w : Tape.west j 0=true := by simp [Tape.west]
  refine ⟨w,w,rfl,rfl,?_,?_⟩
  · intro i h
    have t := Inside.west_piece (a:=r) (b:=s) hi h
    rw [List.append_assoc,List.append_assoc] at t
    exact ⟨t,congrArg P.seed t⟩
  intro i h
  have t := Tape.right_piece (s:=c++s) eq lo h
  exact ⟨t,congrArg P.seed t⟩

theorem splice (P : OneHead) (t : Bits) (u v : Data k) (i : Fin (cuts k)) :
    Tape.Mix P (boundary k i) true
      (P.start (tested t u u)) (P.start (tested t v v)) (P.start (tested t u v)) := by
  rw [pieces u u t,pieces v v t,pieces u v t]
  exact mix_tape P (leftCode u) (leftCode v) (gapCode k) (rightCode u t) (rightCode v t)
    (frame k+i.val) (by rw [left_size,left_size]) (by rw [left_size];omega)
    (by rw [List.length_append,left_size]
        exact Nat.add_le_add_left (i.isLt.le.trans (span_gap k)) _)

theorem inquiry_length (u v : Data k) (b : Bool) :
    (tested (tile b) u v).length=inquiry k := by
  rw [tested,pair_length,dim,show (tile b).length=8 from rfl,inquiry]

def address (k : ℕ) := Shape.encode (2*size k+6) []
theorem query (u v : Data k) :
    tested (address k) u v=Complexity.pair (data u v) (Guard.start (data u v)) := by
  rw [tested,Guard.start,Shores.span,dim];rfl
theorem full (u v : Data k) : (tested (address k) u v).length = overall k := by
  have e : (Guard.start (data u v)).length=Shores.span (data u v) :=
    (Shape.accepted (blank (Inside.blank u v))).1
  rw [query,pair_length,e,Shores.span,dim,overall];omega

end
end KnotRoundTrip.Next.Floor
