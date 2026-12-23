import EBlock

/-! Public controls. Two role flags and three length-L arrays for
known zero, known one, and the index of the first unspecified bit. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT SixPorts
open scoped Classical
noncomputable section

def role (a : Role) (b : Bool) := decide (a=some b)
def mark (b : Bool) (p : Bits) (i : ℕ) := decide (i<p.length ∧ Assignment.get p i=b)
def turn (p : Bits) (i : ℕ) := decide (i=p.length)
def row (L : ℕ) (f : ℕ → Bool) := (List.range L).map f
def flags (a : Role) (L : ℕ) (p : Bits) :=
  [role a false,role a true] ++ (row L (mark false p) ++ (row L (mark true p) ++ row L (turn p)))
def head (a : Role) (L : ℕ) (p : Bits) := pack (flags a L p)
def width (L : ℕ) := 8*(2+3*L)
def lane (L i j : ℕ) := slot (2+(j*L+i))

theorem rows (L : ℕ) (f : ℕ → Bool) : (row L f).length=L := by simp [row]
theorem count (a : Role) (L : ℕ) (p : Bits) : (flags a L p).length=2+3*L := by
  simp only [flags,List.length_append,List.length_cons,List.length_nil,rows];omega
theorem length (a : Role) (L : ℕ) (p : Bits) : (head a L p).length=width L := by
  rw [head,size,count,width]

variable {a : Role} {L i : ℕ} {p w : Bits}
theorem read (e : head a L p <+: w) {j : ℕ} (h : j<2+3*L) :
    Assignment.get w (slot j)=(flags a L p)[j]'(by rw [count];exact h) := by
  obtain ⟨t,rfl⟩ := e
  rw [Assignment.get_append_left _ _ _ (by rw [length,width,slot];omega)]
  exact digit _ _

theorem roles (e : head a L p <+: w) :
    Assignment.get w (slot 0)=role a false ∧ Assignment.get w (slot 1)=role a true :=
  ⟨read e (by omega),read e (by omega)⟩

theorem data (e : head a L p <+: w) (h : i<L) :
    Assignment.get w (lane L i 0)=mark false p i ∧
    Assignment.get w (lane L i 1)=mark true p i ∧
    Assignment.get w (lane L i 2)=turn p i := by
  unfold lane
  rw [read e (by omega),read e (by omega),read e (by omega)]
  simp only [flags,List.getElem_append_right (show [role a false,role a true].length≤2+(_ : ℕ)
    from Nat.le_add_right 2 _),List.length_cons,List.length_nil,Nat.add_sub_cancel_left,
    zero_mul,zero_add,one_mul]
  have q (f : ℕ → Bool) : i<(row L f).length := by rwa [rows]
  have r (f : ℕ → Bool) : (row L f).length≤L+i := by rw [rows];omega
  have t (f : ℕ → Bool) : (row L f).length≤2*L+i := by rw [rows];omega
  refine ⟨?_,?_,?_⟩
  · rw [List.getElem_append_left (q _)]
    simp [row]
  · rw [List.getElem_append_right (r _)]
    simp only [rows,Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (q _)]
    simp [row]
  rw [List.getElem_append_right (t _)]
  simp only [rows,show 2*L+i-L=L+i by omega]
  rw [List.getElem_append_right (r _)]
  simp [row]
end
end KnotRoundTrip.Next.Ports
