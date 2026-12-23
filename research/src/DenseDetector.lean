import DenseRead

/-! A total, uniform comparison predicate. On other CNF data the
predicate is allowed to be wrong; the machine does not receive a
promise bit. The size checks prevent an exponential guess bound. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {k : ℕ}

def small (N j : ℕ) := min (2^j) (N+1)
def magnitude (k m : ℕ) := 2*m*bytes k+10*m*k^2+192*k^3+128*k^2
def frame (N k : ℕ) := magnitude k (small N k)=N
def matchAt (x : W) (k m r j : ℕ) :=
  Assignment.get x (place k r j)=Assignment.get x ((x.length-m*bytes k)+place k r j)
def compare (x : W) :=
  ∃ k<x.length+1, frame x.length k ∧
    ∃ r<small x.length k, ∃ j<k, matchAt x k (small x.length k) r j
def language : Language := {z | compare (Spot.data z)}

theorem rise : StrictMono size := by
  intro i j h
  have t := Nat.pow_le_pow_right (by decide : 0<2) h.le
  have q := Nat.pow_le_pow_left h.le 2
  have d := Nat.pow_lt_pow_left h (by decide : 3≠0)
  rw [exact_length,exact_length]
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 t)
    (show 13*i^2+9*i+2≤13*j^2+9*j+2 by omega)
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left 10 t) q
  omega

theorem room (k : ℕ) : 2^k≤size k := by
  cases k with
  | zero => rw [exact_length];decide
  | succ k =>
    obtain ⟨a,b,_⟩ := scale (Nat.succ_pos k)
    exact a.trans b

theorem shape (k j : ℕ) : frame (size k) j ↔ j=k := by
  rw [frame]
  by_cases h : 2^j≤size k+1
  · rw [small,min_eq_left h,show magnitude j (2^j)=size j from (exact_length _).symm]
    exact rise.injective.eq_iff
  have v : 2≤bytes j := by unfold bytes;omega
  rw [small,min_eq_right (le_of_not_ge h)]
  exact iff_of_false (by
    intro t
    unfold magnitude at t
    have r := Nat.mul_le_mul_left (2*(size k+1)) v
    omega) (fun e => h (e.symm ▸ (room k).trans (Nat.le_succ _)))

theorem test (u v : Table k) (r : ℕ) (q : r<2^k) (j : Fin k) :
    matchAt (raw u v) k (2^k) r j.val ↔
    u ((rows k)[r]'(by rw [indices];exact q)) j≠v ((rows k)[r]'(by rw [indices];exact q)) j := by
  have b : r<(rows k).length := by rw [indices];exact q
  have l : Assignment.get (raw u v) (place k r j.val)=u (rows k)[r] j := by
    rw [raw,formula,CNF.encode_append];exact read_table _ _ _ _ b _
  have t : (raw u v).length-2^k*bytes k=((half u).encode++(center k).encode).length := by
    rw [total,List.length_append,half_size,size,side];omega
  have a : raw u v=((half u).encode++(center k).encode)++(half (neg v)).encode := by
    rw [raw,formula,CNF.encode_append,CNF.encode_append,List.append_assoc]
  have e : Assignment.get (half (neg v)).encode (place k r j.val)=neg v (rows k)[r] j := by
    have h := read_table (neg v) (rows k) [] _ b j
    rw [List.append_nil] at h;exact h
  rw [matchAt,l,t,a,skip,e,neg]
  exact (by decide : ∀ a b : Bool, a=(!b) ↔ a≠b) _ _

theorem full (u v : Table k) : compare (raw u v) ↔ u≠v := by
  have p : k<size k+1 := Nat.lt_succ_of_le (Nat.lt_two_pow_self.le.trans (room k))
  have d : small (size k) k=2^k := min_eq_left ((room k).trans (Nat.le_succ _))
  simp only [compare,total,shape]
  constructor
  · rintro ⟨_,_,rfl,h⟩
    rw [d] at h
    obtain ⟨r,a,j,b,e⟩ := h
    exact fun g => (test u v r a ⟨j,b⟩).mp e (by rw [g])
  intro g
  obtain ⟨x,h⟩ := Function.ne_iff.mp g
  obtain ⟨j,z⟩ := Function.ne_iff.mp h
  have a : x∈rows k := by simp [rows]
  obtain ⟨r,b,e⟩ := List.mem_iff_getElem.mp a
  have l : r<2^k := by rwa [indices] at b
  refine ⟨k,p,rfl,?_⟩
  rw [d]
  exact ⟨_,l,_,j.isLt,(test u v r l j).mpr (by rw [e];exact z)⟩

theorem same (s : Bool) (u v : Table k) :
    input u v∈language ↔ input u v∈Spot.problem s := by
  change compare (Spot.data (NameSwap.panel (raw u v))) ↔ _
  rw [Spot.data,NameSwap.entire,full,(meaning _ _ _).2.2.1]

end
end KnotRoundTrip.Next.Dense
