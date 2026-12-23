import DCube
import Mathlib.Tactic.Linarith

/-! Bit length in the project's actual unary-literal encoding. Each
data bit contributes a pair of equal total length in either state. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {k : ℕ}

def ruler (k : ℕ) := (half (k:=k) (fun _ => false)).encode.length
def span (k : ℕ) := ruler k+(center k).encode.length+ruler k
def total (k : ℕ) := 4*span k+8
def cuts (k : ℕ) := 64*k^4

theorem block (x : Cell k) (b : Bool) :
    (insert x b).encode.length=40+20*k+4*x.1.val+4*x.2.1.val+16*x.2.2.val := by
  cases b <;>
    simp only [insert,forbidden,guardPad,bit,slot,CNF.length_encode,Clause.length_encode,
      List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem same (u v : Data k) : (half u).encode.length=(half v).encode.length := by
  unfold half
  generalize cells k=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,CNF.encode_append,CNF.encode_append,
      List.length_append,List.length_append,block,block,ih]

theorem dimension (u v : Data k) : (source u v).length=span k := by
  rw [source,formula,left,CNF.encode_append,List.length_append,CNF.encode_append,
    List.length_append,same (fun x => !(u x)) (fun _ => false),same v (fun _ => false),
    span,ruler,add_assoc]

theorem flat_count {I : Type} (f : I → CNF) (n : ℕ) (h : ∀ j, (f j).length=n) (xs : List I) :
    (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons j t ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem count_chain (b m : ℕ) : (chain b m).length=4*m+1 := by
  rw [chain,List.length_append,flat_count _ 4 (fun _ => rfl),List.length_range];simp;omega
theorem count_data (u : Data k) : (half u).length=k^3*2 := by
  rw [half,flat_count _ 2 (fun _ => rfl),size]

theorem number (u v : Data k) : (formula u v).length=5*k^3+16*k+4 := by
  simp only [formula,left,center,List.length_append,count_chain,count_data,List.length_replicate]
  omega

def small (n : ℕ) (φ : CNF) := ∀ c∈φ, ∀ l∈c, l.var≤n
theorem small_half (u : Data k) : small (last k) (half u) := by
  intro c m l h
  obtain ⟨x,rfl|rfl⟩ := at_cell.mp m
  · have a := x.1.isLt
    have b := x.2.1.isLt
    have d := (bit x.2.2 (u x)).isLt
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp only [Lit.negVar,slot,last] <;> omega
  have a := (bit x.2.2 (!(u x))).isLt
  simp only [guardPad,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp only [Lit.pos,Lit.negVar,slot,last] <;> omega

theorem flag_bound (b i : ℕ) : flag b i ≤ b+2*i := by unfold flag;split <;> omega
theorem small_chain {b m n : ℕ} (h : b+2*m≤n) : small n (chain b m) := by
  intro c u l v
  rcases member.mp u with ⟨i,t,z⟩|rfl
  · have a := flag_bound b i
    have d := flag_bound b (i+1)
    simp only [box,List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl|rfl|rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at v <;>
      rcases v with rfl|rfl|rfl <;> simp only [Lit.pos,Lit.negVar,slot] <;> omega
  have a := flag_bound b m
  simp only [off,List.mem_cons,List.not_mem_nil,or_false,or_self] at v
  subst l;exact a.trans h

theorem all_small (u v : Data k) : small (last k) (formula u v) := by
  intro c m l z
  rw [formula,List.mem_append,List.mem_append] at m
  rcases m with m|m|m
  · exact small_half _ _ m _ z
  · rcases center_mem.mp m with h|h|h|rfl
    · exact small_chain (by unfold last;omega : 0+2*k ≤ last k) _ h _ z
    · exact small_chain (by unfold last;omega : 2*k+2*k ≤ last k) _ h _ z
    · exact small_chain (by unfold last;omega : 4*k+2*(2*k) ≤ last k) _ h _ z
    simp only [finish,List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl|rfl <;> simp [Lit.pos,Lit.negVar]
  exact small_half _ _ m _ z

theorem upper {φ : CNF} {n : ℕ} (h : φ.Is3CNF) (r : small n φ) :
    φ.encode.length≤φ.length*(14+6*n) := by
  induction φ with
  | nil => simp
  | cons c t ih =>
    have p := ih (fun x m => h x (List.mem_cons_of_mem _ m))
      (fun x m => r x (List.mem_cons_of_mem _ m))
    have l := h c List.mem_cons_self
    have z := r c List.mem_cons_self
    obtain _|⟨a,_|⟨b,_|⟨d,c⟩⟩⟩ := c
    · simp at l
    · simp at l
    · simp at l
    have e : c=[] := by simpa using l
    subst c
    have u := z a (by simp)
    have v := z b (by simp)
    have w := z d (by simp)
    rw [CNF.encode_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simp only [List.length_append,Clause.length_encode,List.foldr_cons,List.foldr_nil,
      Lit.encodeRaw_length,List.length_cons,List.length_nil]
    omega

theorem maximum (k : ℕ) (pos : 0<k) : total k ≤ 6808*k^4 := by
  let f : Data k := fun _ => false
  have s := upper (exact3 f f) (all_small f f)
  change (source f f).length ≤ _ at s
  rw [dimension,number,last] at s
  have e := Nat.pow_le_pow_right pos (by decide : 1≤3)
  rw [pow_one] at e
  have a : span k ≤ 25*k^3*(68*k) :=
    s.trans (Nat.mul_le_mul (by omega) (by omega))
  rw [show 25*k^3*(68*k)=1700*k^4 by ring] at a
  have p : 0<k^4 := Nat.pow_pos pos
  unfold total;omega

theorem cost_end (k m : ℕ) :
    (CNF.encode (List.replicate m (finish k))).length=m*(32*k+18) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,CNF.encode_cons,List.length_append,ih,Nat.succ_mul m (32*k+18)]
    simp only [finish,last,List.length_append,Clause.length_encode,List.foldr_cons,
      List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar,List.length_nil,List.length_cons]
    omega

theorem gap (k : ℕ) : cuts k ≤ 2*(center k).encode.length ∧
    last k ≤ span k ∧ total k ≤ 107*cuts k+6808 := by
  have l : (k^3+1)*(32*k+18)≤(center k).encode.length := by
    simp only [center,CNF.encode_append,List.length_append,cost_end]
    omega
  rw [show (k^3+1)*(32*k+18)=32*k^4+18*k^3+32*k+18 by ring] at l
  refine ⟨by unfold cuts;omega,by unfold last span;omega,?_⟩
  by_cases pos : 0<k
  · have := maximum k pos
    unfold cuts;omega
  have e : k=0 := by omega
  subst k
  let f : Data 0 := fun _ => false
  have s := upper (exact3 f f) (all_small f f)
  change (source f f).length ≤ _ at s
  rw [dimension,number,last] at s
  unfold total cuts;omega

end
end KnotRoundTrip.Next.Inside
