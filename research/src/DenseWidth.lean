import DenseCompare

/-! True unary SAT lengths, including clause separators. The guards
and paired positive selectors have exactly the same lengths at all
tables, including arbitrary off-diagonal ones. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip Finset
open scoped Classical
noncomputable section

def bytes (k : ℕ) := 13*k^2+9*k+2
def side (k : ℕ) := 2^k * bytes k
def size (k : ℕ) := side k + ((center k).encode.length + side k)
def bits (k : ℕ) := k*2^k
variable {k : ℕ}

theorem many (k : ℕ) : Fintype.card (Table k)=2^(bits k) := by
  simp only [Table,Vec,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,bits,pow_mul]
theorem indices (k : ℕ) : (rows k).length=2^k := by
  simp [rows,Vec]

theorem parts (a b : Clause) :
    (Clause.encode (a++b)).length=a.encode.length+b.encode.length := by
  induction a with
  | nil => simp
  | cons l a ih =>
    rw [List.cons_append,Clause.encode_cons,Clause.encode_cons]
    simp only [List.length_append,ih,add_assoc]

theorem tabulate (m : ℕ) {A : Type} (f : Fin m → A) :
    (List.finRange m).map f=List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro i h l;simp

theorem singles (m : ℕ) (f : Fin m → Lit) :
    (Clause.encode (List.ofFn f)).length=∑ i, (2*(f i).var+4) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,Clause.encode_cons,Fin.sum_univ_succ]
    simp only [List.length_append,doubleBits_length,Lit.encodeRaw_length,ih,
      List.length_cons,List.length_nil];omega

theorem blocks (m : ℕ) (f : Fin m → Clause) :
    (Clause.encode (List.ofFn f).flatten).length=∑ i, (f i).encode.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,parts,Fin.sum_univ_succ]
    exact congrArg ((f 0).encode.length + ·) (ih _)

theorem sum_index (k : ℕ) : 2*(∑ i : Fin k, i.val)+k=k*k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  have t := Finset.sum_range_id_mul_two k
  rw [Nat.mul_sub,Nat.mul_one] at t
  have l : k≤k*k := by nlinarith
  omega

theorem short (p : Vec k) : (guard p).encode.length=k^2+3*k := by
  rw [guard,tabulate,singles]
  simp only [sum_add_distrib,←Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith [sum_index k]

theorem balanced (i : Fin k) (b : Bool) :
    (offer i b).encode.length=4*k+16*i.val+14 := by
  cases b <;> simp only [offer,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,atWire,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem printed (v : Vec k) : (options v).encode.length=12*k^2+6*k := by
  rw [options,List.flatMap_def,tabulate,blocks]
  simp only [balanced,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ←Finset.mul_sum]
  nlinarith [sum_index k]

theorem row_size (p v : Vec k) : (CNF.encode [row p v]).length=bytes k := by
  rw [row,CNF.encode_cons,List.length_append,List.length_append,parts,short,printed,bytes]
  simp only [CNF.encode_nil,List.length_nil,List.length_cons];ring

theorem half_size (u : Table k) : (half u).encode.length=side k := by
  have t (l : List (Vec k)) :
      (CNF.encode (l.map (fun p => row p (u p)))).length=l.length*bytes k := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons,←List.singleton_append,CNF.encode_append,List.length_append,row_size,
        ih,List.length_cons,Nat.succ_mul,add_comm]
  rw [half,t,indices];rfl

theorem total (u v : Table k) : (raw u v).length=size k := by
  simp only [raw,formula,CNF.encode_append,List.length_append,half_size,size]

theorem gap_size (k : ℕ) : (gap k).encode.length=10*gapCount k := by
  have h (n : ℕ) : (CNF.encode (List.replicate n taut)).length=10*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,←List.singleton_append,CNF.encode_append,List.length_append,ih,
        show (CNF.encode [taut]).length=10 from rfl];omega
  exact h _

end
end KnotRoundTrip.Next.Dense
