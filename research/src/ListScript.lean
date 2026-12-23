import ListTokens

/-! The scan cost is linear in the length of the serialized requests,
including empty requests and the final rewind of the answer tape. -/
namespace KnotRoundTrip.Next.BatchRead
open Complexity Tally
open scoped Classical
noncomputable section

abbrev Plan := List (W × Bool)
def payload (w : W) := w.flatMap (fun b => [false,b])
def entry (x : W × Bool) := payload x.1 ++ [true,x.2]
def script (l : Plan) := l.flatMap entry
def replies (A : BooleanOracle) (l : Plan) := l.flatMap (fun v => [v.2,A v.1])
def cost (l : Plan) := (l.map (fun v => 3*v.1.length+7)).sum

theorem payload_length (w : W) : (payload w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change ([false,b]++payload w).length=_
    rw [List.length_append,ih,List.length_cons];simp;omega

theorem price (l : Plan) : cost l≤4*(script l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change 3*a.1.length+7+cost l≤4*(entry a++script l).length
    rw [List.length_append,entry,List.length_append,payload_length,
      show [true,a.2].length=2 from rfl]
    omega

theorem length_reply (A : BooleanOracle) (l : Plan) :
    (replies A l).length=2*l.length ∧ (replies A l).length≤(script l).length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons a l h =>
    change ([a.2,A a.1]++replies A l).length=2*(a::l).length ∧
      ([a.2,A a.1]++replies A l).length≤(entry a++script l).length
    simp only [entry,List.length_append,List.length_cons,List.length_nil]
    omega

variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

def yields (u q v : W) (m : ℕ) (d : Γ) :=
  ∀ t, Spells t u → ∀ s, complete P N A (reading P N (.old .copy) s t (tip q) v) m d

theorem write {u q v : W} {m : ℕ} {d : Γ} (w : W)
    (h : yields P N A u (q++w) v m d) :
    yields P N A (payload w++u) q v (m+2*w.length) d := by
  induction w generalizing q with
  | nil => rw [List.append_nil] at h;exact h
  | cons b w ih =>
    have g : q++b::w=q++[b]++w := by simp
    rw [g] at h
    have r := ih h
    intro t z x
    change Spells t (false::b::(payload w++u)) at z
    obtain ⟨a,y⟩ := z.next
    obtain ⟨e,f⟩ := y.next
    rw [List.length_cons,show m+2*(w.length+1)=m+2*w.length+1+1 by omega]
    exact previous P N A (tag P N A x t q v a)
      (previous P N A (push P N A _ _ _ _ e) (r _ f _))

theorem line {v : W} (l : Plan) {m : ℕ} {y : Cfg k N.Q}
    (p : N.reachesIn m (N.initCfg (v++replies A l)) y) (h : N.halted y) :
    yields P N A (script l) [] v (m+v.length+cost l+3) (y.output.cells 1) := by
  induction l generalizing v with
  | nil =>
    have q : v++replies A []=v := List.append_nil v
    rw [q] at p
    intro t a s
    have e : t.read=Γ.blank := a.last
    rw [show m+v.length+cost []+3=m+2+v.length+1 by simp [cost];omega]
    exact completed P N A p h s t e
  | cons a l ih =>
    obtain ⟨w,b⟩ := a
    have q : v++replies A ((w,b)::l)=v++[b,A w]++replies A l := by simp [replies]
    rw [q] at p
    have tail := ih p
    have r := write P N A (q:=[]) (u:=true::b::script l) (v:=v) w
      (m:=m+(v++[b,A w]).length+cost l+3+w.length+5) (d:=y.output.cells 1)
      (dispatch P N A (q:=w) (b:=b) (v:=v) tail)
    have same : script ((w,b)::l)=payload w++(true::b::script l) := by simp [script,entry]
    have time : m+v.length+cost ((w,b)::l)+3=
        m+(v++[b,A w]).length+cost l+3+w.length+5+2*w.length := by
      change m+v.length+(3*w.length+7+cost l)+3=_
      rw [List.length_append,show [b,A w].length=2 from rfl];omega
    rw [same,time];exact r

end
end KnotRoundTrip.Next.BatchRead
