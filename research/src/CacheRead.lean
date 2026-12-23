import CacheTape

/-! Exact prefix configurations. At time j+1 the first j data bits
have already been copied, and data bit j is about to be read.
No divergence of source histories can alter this prefix schedule. -/
namespace KnotRoundTrip.Next.Cache
open Complexity
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)

open TM (idleDir readBackWrite)

def loading (x : W) (i : ℕ) : State M :=
  ⟨.inl false,atHead x (i+1),line k (atHead (x.take i) (i+1)),blank⟩
def stored (x : W) (b : Bool) (j : ℕ) : State M :=
  ⟨.inl b,atHead x (x.length+1),line k (atHead x j),blank⟩

theorem first (x : W) : (machine M).step ((machine M).initCfg x)=some (loading M x 0) := by
  rw [TM.step,ite_eq_right (by intro h;cases h)]
  apply congrArg some
  refine Cfg.ext rfl rfl (funext fun j => ?_) rfl
  change (Tape.init []).writeAndMove (if j.val<k then Γw.blank else readBackWrite Γ.start).toΓ
    (if j.val<k then idleDir Γ.start else .right)=line k (atHead [] 1) j
  rw [line]
  split <;> rfl

theorem write (x : W) {i : ℕ} (t : i<x.length) :
    (machine M).step (loading M x i)=some (loading M x (i+1)) := by
  have n : Γ.ofBool x[i]≠Γ.blank := by cases x[i] <;> decide
  rw [TM.step,ite_eq_right (by intro h;cases h)]
  simp only [loading,machine,act,read_here _ t,true_and,ite_eq_left n,load]
  apply congrArg some
  refine Cfg.ext rfl rfl (funext fun j => ?_) wait
  simp only [line]
  split
  · exact wait
  exact copy _ t

theorem upto (x : W) {i : ℕ} (p : i≤x.length) :
    (machine M).reachesIn (i+1) ((machine M).initCfg x) (loading M x i) := by
  induction i with
  | zero => exact .step (first _ _) .zero
  | succ i ih => exact (machine M).reachesIn_trans (ih (by omega)) (.step (write M _ p) .zero)
theorem copied (x : W) :
    (machine M).reachesIn (x.length+1) ((machine M).initCfg x) (stored M x false (x.length+1)) := by
  have p := upto M x le_rfl
  simpa only [loading,List.take_length,stored] using p

theorem rewind (x : W) (b : Bool) (j : ℕ) :
    (machine M).step (stored M x b (j+1))=some (stored M x true j) := by
  rw [TM.step,ite_eq_right (by intro h;cases h)]
  simp only [stored,machine,act,read_end,ne_eq,not_true_eq_false,and_false,ite_false,turn,last,
    ite_eq_right (off x j)]
  apply congrArg some
  refine Cfg.ext rfl rfl (funext fun r => ?_) wait
  simp only [line]
  split
  · exact wait
  exact retreat x j

theorem rewound (x : W) (j : ℕ) :
    (machine M).reachesIn j (stored M x true j) (stored M x true 0) := by
  induction j with
  | zero => exact .zero
  | succ j ih => exact .step (rewind M x true j) ih

def ready (x : W) := embed M (TM.retargetInputStartedCfg M x (atHead x (x.length+1)))
theorem start (x : W) : (machine M).step (stored M x true 0)=some (ready M x) := by
  rw [TM.step,ite_eq_right (by intro h;cases h)]
  simp only [stored,machine,act,read_end,ne_eq,not_true_eq_false,and_false,ite_false,turn,last,
    read_zero,ite_true]
  apply congrArg some
  refine Cfg.ext rfl rfl (funext fun r => ?_) wait
  simp only [ready,embed,TM.retargetInputStartedCfg,line]
  split
  · exact wait
  rfl

theorem setup (x : W) :
    (machine M).reachesIn (2*x.length+3) ((machine M).initCfg x) (ready M x) := by
  have r := (machine M).reachesIn_trans (copied M x) (.step (rewind M x false x.length)
    ((machine M).reachesIn_trans (rewound M x x.length) (.step (start M x) .zero)))
  convert r using 1;omega
end
end KnotRoundTrip.Next.Cache
