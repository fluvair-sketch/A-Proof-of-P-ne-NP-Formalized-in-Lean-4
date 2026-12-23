import DenseTheorem

/-! A direct reader for the same dense family. It uses a literal
position in the FULL middle board's decoded first column. This lets
us compare with an honest P predicate without doing general SAT. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem skip (x y : W) (i : ℕ) :
    Assignment.get (x++y) (x.length+i)=Assignment.get y i := by
  rw [Assignment.get,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl

theorem join (a b : Clause) : Clause.encode (a++b)=a.encode++b.encode := by
  induction a with
  | nil => simp
  | cons l a ih =>
    simp only [List.cons_append,Clause.encode_cons,ih,List.append_assoc]

theorem pos_run (j : ℕ) : doubleBits (Lit.pos j).encodeRaw=List.replicate (2*(j+1)) true := by
  rw [←doubleBits_replicate_true,List.replicate_succ];rfl

theorem read_one (i : Fin k) (b : Bool) (x : W) :
    Assignment.get ((offer i b).encode++x) (2*(k+4*i.val+1))=b := by
  rw [offer,Clause.encode_cons,pos_run,List.append_assoc,List.append_assoc]
  cases b
  · have t : atWire (i,false,false)=k+4*i.val := by simp [atWire]
    rw [t,Assignment.get,List.getElem?_append_right (by rw [List.length_replicate]),
      List.length_replicate,Nat.sub_self]
    rfl
  have t : atWire (i,true,false)=k+4*i.val+1 := by simp [atWire]
  rw [t,Assignment.get,List.getElem?_append_left (by rw [List.length_replicate];omega)]
  simp

def offset (k a j : ℕ) := (4*k+16*a+6)*j+8*j^2+2*(k+4*(a+j)+1)
def place (k r j : ℕ) := r*bytes k+(k^2+3*k+offset k 0 j)
theorem shift (k a j : ℕ) :
    offset k a (j+1)=(4*k+16*a+14)+offset k (a+1) j := by unfold offset;ring

theorem read_options (v : Vec k) (a m : ℕ) (f : Fin m → Fin k)
    (ok : ∀ i, (f i).val=a+i.val) (x : W) (j : Fin m) :
    Assignment.get (Clause.encode (List.ofFn (fun i => offer (f i) (v (f i)))).flatten++x)
      (offset k a j.val)=v (f j) := by
  induction m generalizing a with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,join,List.append_assoc]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,show offset k a 0=2*(k+4*(f 0).val+1) by simp [offset,ok]]
      exact read_one _ _ _
    | succ j =>
      have t : (offer (f 0) (v (f 0))).encode.length=4*k+16*a+14 := by
        rw [balanced,ok];simp
      rw [Fin.val_succ,shift,←t,skip]
      exact ih (a+1) (fun i => f i.succ) (by intro i;rw [ok,Fin.val_succ];omega) j

theorem read_row (p v : Vec k) (x : W) (j : Fin k) :
    Assignment.get (CNF.encode [row p v]++x) (k^2+3*k+offset k 0 j.val)=v j := by
  rw [CNF.encode_cons,CNF.encode_nil,List.append_nil,row,join,List.append_assoc,
    List.append_assoc,←short p,skip,options,List.flatMap_def,tabulate]
  exact read_options v 0 k id (fun i => (Nat.zero_add _).symm) _ j

theorem read_table (v : Table k) (ps : List (Vec k)) (x : W) (r : ℕ) (l : r<ps.length)
    (j : Fin k) :
    Assignment.get (CNF.encode (ps.map (fun p => row p (v p)))++x) (place k r j.val)=v ps[r] j := by
  induction ps generalizing r with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.map_cons,←List.singleton_append,CNF.encode_append,List.append_assoc]
    cases r with
    | zero =>
      rw [place,zero_mul,zero_add,List.getElem_cons_zero]
      exact read_row _ _ _ _
    | succ r =>
      have e (j) : place k (r+1) j=(CNF.encode [row p (v p)]).length+place k r j := by
        rw [row_size,place,place,Nat.succ_mul];omega
      rw [e,skip,List.getElem_cons_succ]
      exact ih r (Nat.lt_of_succ_lt_succ l)

end
end KnotRoundTrip.Next.Dense
