import VLBinaryDynamics

/-!
Every paired word contains all five symbols in both clock windows.
At every degree, all 16 binary laws reduce to constants, the first
data symbol, or an affine transform of the same adjacent-sum parity.
-/
namespace VerifierLift.Binary
open BinaryLaws Cone Complexity PNP.TriangleSimulation
open LivePairs (Query)

def raw (u : Query) := pair u.1 u.2
def first (u : Query) := symbolAt (raw u) 1

theorem occurs (u : Query) {r : ℕ} (hr : (raw u).length+2≤r) (s : Fin 5) :
    ∃ i : ℤ, -(r:ℤ) ≤ i ∧ i ≤ r ∧ symbolAt (raw u) i=s := by
  let t := u.1.flatMap (fun b => [b,b])
  have sep : raw u=t++(false::true::u.2) := by
    simp [raw,pair,delimit,t,List.append_assoc]
  have len : t.length+2≤(raw u).length := by simp [sep]
  rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 by omega) with h|h|h|h|h <;> subst s
  · have e : (raw u)[t.length]?=some false := by
      rw [sep,List.getElem?_append_right (by omega),Nat.sub_self];rfl
    exact ⟨((t.length+1:ℕ):ℤ),by omega,by omega,by simp [symbolAt,e]⟩
  · have e : (raw u)[t.length+1]?=some true := by
      rw [sep,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl
    exact ⟨((t.length+2:ℕ):ℤ),by omega,by omega,by simp [symbolAt,e]⟩
  · exact ⟨-1,by omega,by omega,rfl⟩
  · exact ⟨0,by omega,by omega,rfl⟩
  · exact ⟨(((raw u).length+1:ℕ):ℤ),by omega,by omega,by simp [symbolAt]⟩

theorem head_symbol (u : Query) : first u=0 ∨ first u=1 := by
  rcases u with ⟨(_|⟨b,t⟩),p⟩
  · exact Or.inl rfl
  · cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

def LeftSite (op : Bin) := ∀ a b c, g op a b c = a
def RightSite (op : Bin) := ∀ a b c, g op a b c = c

set_option maxHeartbeats 1300000 in
theorem branch (op : Bin) (s : Skip op) :
    Absorb op ∨ LeftSite op ∨ RightSite op ∨ Split op 0 ∨ Split op 1 := by
  let f (a b c d : Bit) : Bin := fun i j =>
    if i=0 then (if j=0 then a else b) else (if j=0 then c else d)
  have all : ∀ a b c d, let t := f a b c d
      Skip t → Absorb t ∨ LeftSite t ∨ RightSite t ∨ Split t 0 ∨ Split t 1 := by
    simp only [f,Skip,Absorb,LeftSite,RightSite,Split]
    decide +kernel
  have rep : op = f (op 0 0) (op 0 1) (op 1 0) (op 1 1) := by
    funext i j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl
  rw [rep] at s ⊢
  exact all _ _ _ _ s

theorem keep_left {op : Bin} (h : Left op) (x : Line) (n : ℕ) (i : ℤ) :
    run op x (n+1) i = op (x i) (x (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [two,h];exact ih

theorem keep_right {op : Bin} (h : Right op) (x : Line) (n : ℕ) (i : ℤ) :
    run op x (n+1) i = op (x (i+n)) (x (i+n+1)) := by
  induction n generalizing i with
  | zero => simp [run,Cone.next]
  | succ n ih =>
    rw [two,h]
    have e := ih (i+1)
    rw [run,Cone.next,show i+1+1=i+2 by omega,
      show i+1+(n:ℤ)=i+(↑(n+1:ℕ)) by omega] at e
    exact e

theorem center {op : Bin} (h : Stable op) (x : Line) (n : ℕ) (i : ℤ) :
    run op x (2*(n+1)) i = run op x 2 (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have eq : run op x (2*n+4) i=run op x (2*n+2) (i+1) := by
      rw [two _ _ (2*n+2),two _ _ (2*n),two _ _ (2*n),two _ _ (2*n)]
      simp only [Int.add_assoc,show (1:ℤ)+1=2 by decide,show (1:ℤ)+2=3 by decide,
        show (2:ℤ)+1=3 by decide,show (2:ℤ)+2=4 by decide]
      exact h _ _ _ _ _
    rw [show 2*(n.succ+1)=2*n+4 by omega,eq,show 2*n+2=2*(n+1) by omega,ih]
    congr 1
    omega

theorem common {u v : Query} {r s : ℕ} (hu : (raw u).length+2≤r) (hv : (raw v).length+2≤s)
    (hd : first u=first v) (t : BinaryTable 2)
    (same : val r (initial t.seed (raw u))=val s (initial t.seed (raw v))) :
    apex t.op r (initial t.seed (raw u))=apex t.op s (initial t.seed (raw v)) := by
  let start := fun a : Query => initial t.seed (raw a)
  have border (a : Query) {n : ℕ} (ok : (raw a).length+2≤n) :
      start a (-n)=t.seed 2 ∧ start a (-(n:ℤ)+1)=t.seed 2 ∧
      start a ((n:ℤ)-1)=t.seed 4 ∧ start a n=t.seed 4 := by
    have left (i : ℤ) (lo : i<0) : start a i=t.seed 2 := by
      cases i with
      | ofNat j => change (j:ℤ)<0 at lo;omega
      | negSucc _ => rfl
    have right (i : ℤ) (hi : (raw a).length < i) : start a i=t.seed 4 := by
      cases i with
      | ofNat j =>
        change ((raw a).length:ℤ) < (j:ℤ) at hi
        cases j with
        | zero => omega
        | succ j =>
          exact congrArg t.seed (by simp [symbolAt,List.getElem?_eq_none (show (raw a).length≤j by omega)])
      | negSucc j =>
        have z : Int.negSucc j < 0 := Int.negSucc_lt_zero j
        omega
    exact ⟨left _ (by omega),left _ (by omega),right _ (by omega),right _ (by omega)⟩
  have hit (h : Absorb t.op) :
      apex t.op r (start u)=apex t.op s (start v) := by
    obtain ⟨z,hz⟩ := h
    by_cases found : ∃ i, t.seed i=z
    · obtain ⟨i,h⟩ := found
      have give (a : Query) {n : ℕ} (ok : (raw a).length+2≤n) :
          apex t.op n (start a)=z := by
        obtain ⟨j,l,e,d⟩ := occurs a ok i
        rw [apex_eq]
        exact reach_abs hz _ _ _ j l (by omega) ((congrArg t.seed d).trans h)
      exact (give _ hu).trans (give _ hv).symm
    · have flat (a : Query) (n : ℕ) (hn : 0<n) :
          apex t.op n (start a) = t.op (t.seed 0) (t.seed 0) := by
        have base : ∀ j, start a j=t.seed 0 := by
          intro j
          have b : start a j≠z := fun e => found ⟨_,e⟩
          have c : t.seed 0≠z := fun e => found ⟨_,e⟩
          omega
        have idem : t.op (t.op (t.seed 0) (t.seed 0)) (t.op (t.seed 0) (t.seed 0)) =
            t.op (t.seed 0) (t.seed 0) := by
          by_cases e : t.op (t.seed 0) (t.seed 0) = z
          · rw [e];exact (hz z).1
          have c : t.seed 0≠z := fun e => found ⟨_,e⟩
          have d : t.op (t.seed 0) (t.seed 0)=t.seed 0 := by omega
          rw [d]
          exact d
        have run_const (m : ℕ) (j : ℤ) :
            run t.op (start a) (m+1) j=t.op (t.seed 0) (t.seed 0) := by
          induction m generalizing j with
          | zero => simp only [run,Cone.next,base]
          | succ m ih => rw [run,Cone.next,ih,ih];exact idem
        rw [apex_eq]
        rw [show 2*n=2*n-1+1 by omega,run_const]
      exact (flat u r (by omega)).trans (flat v s (by omega)).symm
  change apex t.op r (start u)=apex t.op s (start v)
  obtain ⟨l,a,b,c⟩ := border u hu
  obtain ⟨l',a',b',c'⟩ := border v hv
  rcases classify t.op with h|h|h|h|h
  · exact hit h
  · rw [apex_eq,apex_eq,show 2*r=2*r-1+1 by omega,show 2*s=2*s-1+1 by omega,
      keep_left h,keep_left h,l,l',a,a']
  · rw [apex_eq,apex_eq,show 2*r=2*r-1+1 by omega,show 2*s=2*s-1+1 by omega,
      keep_right h,keep_right h,show -(r:ℤ)+↑(2*r-1:ℕ)=r-1 by omega,
      show -(s:ℤ)+↑(2*s-1:ℕ)=s-1 by omega,b,b',Int.sub_add_cancel,Int.sub_add_cancel,c,c']
  · rcases branch _ h with t0|t0|t0|t0|t0
    · exact hit t0
    · have law (x : Line) (n : ℕ) (i : ℤ) : run t.op x (2*n) i=x i := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Nat.mul_succ,two,t0,ih]
      rw [apex_eq,apex_eq,law,law,l,l']
    · have law (x : Line) (n : ℕ) (i : ℤ) : run t.op x (2*n) i=x (i+2*n) := by
        induction n generalizing i with
        | zero => simp [run]
        | succ n ih => rw [Nat.mul_succ,two,t0,ih];congr 1;omega
      rw [apex_eq,apex_eq,law,law,show -(r:ℤ)+2*r=r by omega,show -(s:ℤ)+2*s=s by omega,c,c']
    · rw [split_apex t0 _ (by omega),split_apex t0 _ (by omega),show val r (start u)=val s (start v) from same]
    · rw [split_apex t0 _ (by omega),split_apex t0 _ (by omega),show val r (start u)=val s (start v) from same]
  · have ctr (x : Line) {n : ℕ} (ok : n≥1) :
        apex t.op n x=g t.op (x (-1)) (x 0) (x 1) := by
      rw [apex_eq]
      have e := center h x (n-1) (-n)
      rw [show n-1+1=n by omega,show -(n:ℤ)+↑(n-1:ℕ) = -1 by omega] at e
      rw [e];rfl
    rw [ctr _ (by omega),ctr _ (by omega)]
    have e : start u 1=start v 1 := congrArg t.seed hd
    rw [e];rfl

end VerifierLift.Binary
