import Cone
import Complexitylib.Encoding.Pairing

/-!
All two-state triangular tables on paired words of a power-of-two
padded length. The skip case doubles a two-step identity all the way
to the two endpoints. The other four cases use the shared first bit,
the blanks and the support supplied by the delimiter. This generalizes
the fixed stride in RootExample and the tape support in PairedCone.
-/
namespace BarrierRoundTrip.PowerCone
open BinaryLaws Cone Complexity PNP.TriangleSimulation

private def doubled (x : Word) := x.flatMap fun b => [b,b]

private theorem double_len (x : Word) : (doubled x).length = 2 * x.length := by
  have h := delimit_length x
  change (doubled x ++ [false,true]).length = _ at h
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  omega

private theorem letter {w : Word} {i : ℕ} {b : Bool} (h : w[i]? = some b) :
    symbolAt w (Int.ofNat (i+1)) = if b then 1 else 0 := by
  cases b <;> simp [symbolAt,h]

private theorem symbols (x p : Word) {r : ℕ} (hr : (pair x p).length + 2 ≤ r)
    (z : Fin 5) :
    ∃ i : ℤ, -(r:ℤ) ≤ i ∧ i ≤ r ∧ symbolAt (pair x p) i = z := by
  have len := double_len x
  have size := pair_length x p
  have split : pair x p = doubled x ++ (false :: true :: p) := by
    simp [pair,delimit,doubled,List.append_assoc]
  rcases (show z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 by omega) with h|h|h|h|h <;> subst z
  · refine ⟨(((doubled x).length+1:ℕ):ℤ), by omega, by omega, ?_⟩
    have e : (pair x p)[(doubled x).length]? = some false := by
      rw [split,List.getElem?_append_right (by omega),Nat.sub_self]; rfl
    exact letter e
  · refine ⟨((((doubled x).length+1)+1:ℕ):ℤ), by omega, by omega, ?_⟩
    have e : (pair x p)[(doubled x).length+1]? = some true := by
      rw [split,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; rfl
    exact letter e
  · exact ⟨-1,by omega,by omega,rfl⟩
  · exact ⟨0,by omega,by omega,rfl⟩
  · refine ⟨(((pair x p).length+1:ℕ):ℤ), by omega, by omega, ?_⟩
    simp [symbolAt]

private theorem twice (op : Bin) (x : Line) (n : ℕ) (i : ℤ) :
    run op x (n+2) i = g op (run op x n i) (run op x n (i+1)) (run op x n (i+2)) := by
  simp only [run, Cone.next, g, Int.add_assoc]
  rfl

private theorem doubleLaw (op : Bin) (h : Skip op) (a b c : Fin 2) :
    g op (g op a 0 b) 0 (g op b 0 c) = g op a 0 c := by
  let tab (p q r s : Fin 2) : Bin := fun u v =>
    if u = 0 then (if v = 0 then p else q) else (if v = 0 then r else s)
  have all : ∀ p q r s : Fin 2, let f := tab p q r s
    Skip f → ∀ x y z, g f (g f x 0 y) 0 (g f y 0 z) = g f x 0 z := by
    simp only [tab, Skip]
    decide +kernel
  have repr : op = tab (op 0 0) (op 0 1) (op 1 0) (op 1 1) := by
    have bits : ∀ t : Fin 2, t=0 ∨ t=1 := by decide
    funext u v
    rcases bits u with rfl|rfl <;> rcases bits v with rfl|rfl <;> rfl
  rw [repr] at h ⊢
  exact all _ _ _ _ h a b c

private def Jump (op : Bin) (d : ℕ) := ∀ (x : Line) (n : ℕ) (i : ℤ),
  run op x (n+d) i = g op (run op x n i) 0 (run op x n (i+d))

private theorem jump_pow (op : Bin) (h : Skip op) (k : ℕ) : Jump op (2*2^k) := by
  have dbl {d : ℕ} (j : Jump op d) : Jump op (d+d) := by
    intro x n i
    rw [← Nat.add_assoc, j x (n+d), j x n i, j x n (i+d), doubleLaw op h]
    simp [Int.add_assoc]
  induction k with
  | zero =>
    change Jump op 2
    intro x n i
    rw [twice]
    exact h _ _ _ _
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    exact dbl ih

theorem endpoints (op : Bin) (h : Skip op) (w : Line) (r k : ℕ) (pow : r = 2^k) :
    run op w (2*r) (-(r:ℤ)) = g op (w (-r)) 0 (w r) := by
  have leap := jump_pow op h k
  rw [← pow] at leap
  have tr := leap w 0 (-r)
  rw [Nat.zero_add, show -(r:ℤ)+↑(2*r:ℕ)=(r:ℤ) by omega] at tr
  exact tr

private theorem binary (a p b q : Word)
    (first : (pair a p)[0]? = (pair b q)[0]?)
    (len : (pair a p).length = (pair b q).length) (t : BinaryTable 2)
    (r k : ℕ) (hr : (pair a p).length+2 ≤ r) (pow : r = 2^k) :
    apex t.op r (initial t.seed (pair a p)) =
      apex t.op r (initial t.seed (pair b q)) := by
  let x := initial t.seed (pair a p)
  let y := initial t.seed (pair b q)
  have outside (i : ℤ) (h : i ≤ 1 ∨ (r:ℤ)-1 ≤ i) : x i = y i := by
    apply congrArg t.seed
    cases i with
    | negSucc _ => rfl
    | ofNat i =>
      cases i with
      | zero => rfl
      | succ j =>
        change (↑(j+1:ℕ):ℤ) ≤ 1 ∨ (r:ℤ)-1 ≤ (↑(j+1:ℕ):ℤ) at h
        have e : (pair a p)[j]? = (pair b q)[j]? := by
          rcases h with early|late
          · exact (show j=0 by omega).symm ▸ first
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        simp only [symbolAt,e]
  change apex t.op r x = apex t.op r y
  rw [apex_eq,apex_eq]
  rcases classify t.op with ⟨z,absorb⟩ | left | right | skip | stable
  · by_cases seen : ∃ s, t.seed s = z
    · obtain ⟨s,hs⟩ := seen
      obtain ⟨i,lo,hi,e⟩ := symbols a p hr s
      obtain ⟨j,lj,hj,f⟩ := symbols b q (r:=r) (by omega) s
      have hx : x i = z := (congrArg t.seed e).trans hs
      have hy : y j = z := (congrArg t.seed f).trans hs
      exact (reach_abs absorb x _ _ i lo (by omega) hx).trans
        (reach_abs absorb y _ _ j lj (by omega) hy).symm
    · have eq : x = y := by
        funext i
        have hx : x i ≠ z := fun e => seen ⟨_, e⟩
        have hy : y i ≠ z := fun e => seen ⟨_, e⟩
        omega
      rw [eq]
  · have fixed (w : Line) (n : ℕ) (i : ℤ) :
        run t.op w (n+1) i = t.op (w i) (w (i+1)) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [twice, left]; exact ih
    rw [show 2*r = (2*r-1)+1 by omega, fixed, fixed, outside _ (by omega), outside _ (by omega)]
  · have fixed (w : Line) (n : ℕ) (i : ℤ) :
        run t.op w (n+1) i = t.op (w (i+n)) (w (i+n+1)) := by
      induction n generalizing i with
      | zero => simp [run, Cone.next]
      | succ n ih =>
        rw [twice, right]
        have e := ih (i+1)
        rw [show i+1+n=i+↑(n+1:ℕ) by omega, run, Cone.next, show i+1+1=i+2 by omega] at e
        exact e
    rw [show 2*r = (2*r-1)+1 by omega, fixed, fixed, outside _ (by omega), outside _ (by omega)]
  · rw [endpoints t.op skip x r k pow, endpoints t.op skip y r k pow,
      outside _ (by omega), outside _ (by omega)]
  · have mid (w : Line) (n : ℕ) (i : ℤ) :
        run t.op w (2*(n+1)) i = run t.op w 2 (i+n) := by
      induction n generalizing i with
      | zero => simp
      | succ n ih =>
        rw [show 2*(n.succ+1) = 2*n+2+2 by omega, twice, twice, twice, twice]
        simp only [Int.add_assoc, show (1:ℤ)+1=2 by decide, show (1:ℤ)+2=3 by decide,
          show (2:ℤ)+1=3 by decide, show (2:ℤ)+2=4 by decide]
        rw [stable]
        have e := ih (i+1)
        rw [show 2*(n+1)=2*n+2 by omega, twice, show i+1+1=i+2 by omega,
          show i+1+2=i+3 by omega, show i+1+n=i+↑(n+1:ℕ) by omega] at e
        exact e
    have center (w : Line) : run t.op w (2*r) (-r) = run t.op w 2 (-1) := by
      have c := mid w (r-1) (-r)
      rw [show r-1+1=r by omega, show -(r:ℤ)+↑(r-1:ℕ) = -1 by omega] at c
      exact c
    rw [center, center]
    change g t.op (x (-1)) (x 0) (x 1) = g t.op (y (-1)) (y 0) (y 1)
    rw [outside _ (by omega), outside _ (by omega), outside _ (by omega)]

/-- No upper bound on the positive clock degree is needed. -/
theorem any_degree (a p b q : Word)
    (first : (pair a p)[0]? = (pair b q)[0]?)
    (len : (pair a p).length = (pair b q).length) (k : ℕ)
    (pow : (pair a p).length+2 = 2^k) (d : ℕ) (hd : 0 < d) (t : BinaryTable 2) :
    (Probe.mk d 2 t).answer (pair a p) = (Probe.mk d 2 t).answer (pair b q) := by
  have hr := Nat.pow_le_pow_right (show 0 < (pair a p).length+2 by omega) hd
  have power : ((pair a p).length+2)^d = 2^(k*d) := by rw [pow,Nat.pow_mul]
  simp only [Probe.answer,radius,← len]
  exact congrArg Fin.val (binary a p b q first len t _ _ (by simpa using hr) power)

/-- Only the first public bit must agree. The two formulas may differ. -/
theorem paired_of_first (a p b q : Word)
    (first : (pair a p)[0]? = (pair b q)[0]?)
    (len : (pair a p).length = (pair b q).length) (k : ℕ)
    (pow : (pair a p).length+2 = 2^k) :
    signature 2 (pair a p) = signature 2 (pair b q) := by
  change (inventory 2).map (fun c => c.answer (pair a p)) =
    (inventory 2).map (fun c => c.answer (pair b q))
  apply List.map_congr_left
  rintro ⟨d,m,t⟩ hm
  obtain ⟨⟨lo,_⟩,u,v⟩ := mem_inventory.mp hm
  change 0 < m at u
  change m ≤ 2 at v
  rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
  · exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))
  · exact any_degree a p b q first len k pow d lo t

theorem paired (x p q : List Bool)
    (len : (Complexity.pair x p).length = (Complexity.pair x q).length)
    (k : ℕ) (pow : (Complexity.pair x p).length+2 = 2^k) :
    signature 2 (Complexity.pair x p) = signature 2 (Complexity.pair x q) := by
  apply paired_of_first x p x q _ len k pow
  have l := delimit_length x
  rw [pair,pair,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]

end BarrierRoundTrip.PowerCone

#print axioms BarrierRoundTrip.PowerCone.endpoints
#print axioms BarrierRoundTrip.PowerCone.any_degree
#print axioms BarrierRoundTrip.PowerCone.paired_of_first
#print axioms BarrierRoundTrip.PowerCone.paired
