import VLBinaryKey

/-!
An exact, constant-sized summary for the whole binary table, even
when the two words have different lengths. The origin term drops out
by symmetry. On any one length stratum only three bits depend on data.
-/
namespace VerifierLift.Binary
open BinaryLaws Cone Complexity PNP.TriangleSimulation
open LivePairs (Query view)

def left : Line := fun i => if i<0 then 1 else 0
def origin : Line := fun i => if i=0 then 1 else 0
def right (m : ℕ) : Line := fun i => if (m:ℤ) < i then 1 else 0
def active (w : List Bool) : Line := fun i => if symbolAt w i=1 then 1 else 0

theorem symmetric (x : Line) (even : ∀ i : ℤ, x (-i)=x i) {n : ℕ} (pos : 0<n) :
    val n x=0 := by
  have law (m : ℕ) (i : ℤ) : flow x m (-i)=flow x m i := by
    induction m generalizing i with
    | zero => exact even _
    | succ m ih =>
      rw [flow,Binary.next,Binary.next,show -i-1= -(i+1) by omega,
        show -i+1= -(i-1) by omega,ih,ih,add_comm]
  cases n with
  | zero => omega
  | succ n =>
    change flow x n (0-1)+flow x n (0+1)=0
    rw [zero_sub,law,zero_add,double]

theorem initialization (s : Fin 5 → Bit) (w : List Bool) :
    initial s w = (fun _ => s 0) +
      (fun i => (s 2+s 0)*left i) +
      (fun i => (s 3+s 0)*origin i) +
      (fun i => (s 4+s 0)*right w.length i) +
      (fun i => (s 1+s 0)*active w i) := by
  have cancel (a b : Bit) : a+(b+a)=b := by rw [add_comm b,← add_assoc,double,zero_add]
  funext i
  have region : (symbolAt w i=2 ∧ i<0) ∨ (symbolAt w i=3 ∧ i=0) ∨
      (symbolAt w i=4 ∧ (w.length:ℤ) < i) ∨
      ((symbolAt w i=0 ∨ symbolAt w i=1) ∧ 0 < i ∧ i≤w.length) := by
    cases i with
    | negSucc j => exact Or.inl ⟨rfl, Int.negSucc_lt_zero j⟩
    | ofNat j =>
      change (symbolAt w (j:ℤ)=2 ∧ (j:ℤ)<0) ∨ (symbolAt w (j:ℤ)=3 ∧ (j:ℤ)=0) ∨
        (symbolAt w (j:ℤ)=4 ∧ (w.length:ℤ) < (j:ℤ)) ∨
        ((symbolAt w (j:ℤ)=0 ∨ symbolAt w (j:ℤ)=1) ∧ 0<(j:ℤ) ∧ (j:ℤ)≤w.length)
      cases j with
      | zero => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      | succ j =>
        by_cases h : j<w.length
        · refine Or.inr (Or.inr (Or.inr ⟨?_,by omega,by omega⟩))
          cases e : w[j] <;> simp [symbolAt,List.getElem?_eq_getElem h,e]
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [symbolAt,List.getElem?_eq_none (not_lt.mp h)],by omega⟩))
  simp only [Pi.add_apply,initial,active,left,right,origin]
  rcases region with ⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e|e,h,t⟩
  all_goals rw [e];split_ifs <;> first | omega | simp [cancel]

theorem expression (s : Fin 5 → Bit) (w : List Bool) {n : ℕ} (pos : 0<n) :
    val n (initial s w)=(s 2+s 0)*val n left + (s 4+s 0)*val n (right w.length) +
      (s 1+s 0)*val n (active w) := by
  have a : flow (fun _ => s 0) n 0=0 := symmetric _ (fun _ => rfl) pos
  have b : flow origin n 0=0 := symmetric _ (by intro i;simp [origin]) pos
  rw [initialization]
  simp only [val,affine,times,a,b,zero_add,mul_zero,add_zero]

def clock (u : Query) (d : ℕ) := radius d (raw u)
def marker (m d : ℕ) := (val ((m+2)^d) left,val ((m+2)^d) (right m))
def signal (u : Query) (d : ℕ) := val (clock u d) (active (raw u))
def tags (u : Query) (d : ℕ) := (marker (raw u).length d,signal u d)

theorem extent (u : Query) {d : ℕ} (hd : 0<d) : (raw u).length+2≤clock u d := by
  simpa [clock,radius] using Nat.pow_le_pow_right (show 0<(raw u).length+2 by omega) hd

theorem one_table {u v : Query} {d : ℕ} (hd : 0<d) (head : first u=first v)
    (eq : tags u d=tags v d) (t : BinaryTable 2) :
    (Probe.mk d 2 t).answer (raw u)=(Probe.mk d 2 t).answer (raw v) := by
  apply congrArg Fin.val
  apply common (extent u hd) (extent v hd) head t
  obtain ⟨⟨l,r⟩,c⟩ := (show (val (clock u d) left=val (clock v d) left ∧
      val (clock u d) (right (raw u).length)=val (clock v d) (right (raw v).length)) ∧
      val (clock u d) (active (raw u))=val (clock v d) (active (raw v)) by
    simpa only [tags,marker,signal,clock,radius,Prod.mk.injEq] using eq)
  rw [expression _ _ (show 0<clock u d by have := extent u hd;omega),
    expression _ _ (show 0<clock v d by have := extent v hd;omega),l,r,c]

def key (u : Query) := (first u,tags u 1,tags u 2)

theorem agrees {u v : Query} (e : key u=key v) : view 2 u=view 2 v := by
  simp only [key,Prod.mk.injEq] at e
  change (inventory 2).map (fun c => c.answer (raw u)) =
    (inventory 2).map (fun c => c.answer (raw v))
  apply List.map_congr_left
  rintro ⟨d,m,t⟩ h
  obtain ⟨⟨lo,hi⟩,a,b⟩ := mem_inventory.mp h
  change 0<m at a
  change m≤2 at b
  change 0<d at lo
  change d≤2 at hi
  rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
  · exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · exact one_table lo e.1 e.2.1 t
  · exact one_table lo e.1 e.2.2 t

end VerifierLift.Binary
