import PowerCone

/-!
Two-state triangular probes at arbitrary radii. A site used by the skip
law lies 2s steps to the left of the right endpoint, with s a submask of
the radius. This follows by splitting off the largest power of two.
PowerCone supplies the power-of-two endpoint theorem. The four other
cases below reuse its finite support, boundary and center arguments.
-/
namespace BarrierRoundTrip.MaskedCone
open BinaryLaws Cone Complexity PNP.TriangleSimulation

private theorem translate (op : Bin) (w : Line) (n : ℕ) (k i : ℤ) :
    run op (fun j => w (k+j)) n i = run op w n (k+i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [run, Cone.next, ih, Int.add_assoc]

private theorem append (op : Bin) (w : Line) (n m : ℕ) :
    run op w (n+m) = run op (run op w n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,run,ih]; rfl

/-- An endpoint test anywhere on any intermediate row. -/
private theorem jump (op : Bin) (h : Skip op) (w : Line) (n k : ℕ) (i : ℤ) :
    run op w (n+2*2^k) i =
      g op (run op w n i) 0 (run op w n (i+↑(2*2^k:ℕ))) := by
  let d := 2^k
  have e := PowerCone.endpoints op h (fun j => run op w n (i+(d:ℤ)+j)) d k rfl
  rw [translate, show i+(d:ℤ)+(-(d:ℤ))=i by omega,
      show i+(d:ℤ)+(d:ℤ)=i+↑(2*d:ℕ) by omega] at e
  rw [append]
  exact e

private theorem lift_bits {s u k : ℕ} (low : u < 2^k) (sub : s &&& u = s) :
    (s &&& (u + 2^k) = s) ∧ ((s+2^k) &&& (u+2^k) = s+2^k) := by
  have small := Nat.and_lt_two_pow s low
  rw [sub] at small
  rw [← Nat.or_two_pow_eq_add_of_lt low, ← Nat.or_two_pow_eq_add_of_lt small]
  constructor
  · rw [Nat.and_or_distrib_left,sub]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_and]
    cases s.testBit i <;> rfl
  · rw [← Nat.or_and_distrib_right,sub]

/-- General compressed dependency cone, measured from the right end.
The arbitrary starting coordinate is needed when one half is shifted. -/
theorem mask_run (op : Bin) (h : Skip op) (x y : Line) (r : ℕ) (i : ℤ)
    (same : ∀ s : ℕ, s &&& r = s →
      x (i+↑(2*r:ℕ)-↑(2*s:ℕ)) = y (i+↑(2*r:ℕ)-↑(2*s:ℕ))) :
    run op x (2*r) i = run op y (2*r) i := by
  induction r using Nat.strongRecOn generalizing i with
  | ind r ih =>
    by_cases zero : r=0
    · subst r
      simpa [run] using same 0 rfl
    let k := r.log2
    have bounds : 2^k ≤ r ∧ r < 2^(k+1) := (Nat.log2_eq_iff zero).mp rfl
    rw [Nat.pow_succ 2 k] at bounds
    let u := r - 2^k
    have low : u < 2^k := by unfold u; omega
    have decomp : r = u + 2^k := by unfold u; omega
    have lt : u < r := by omega
    have split (w : Line) : run op w (2*r) i =
        g op (run op w (2*u) i) 0 (run op w (2*u) (i+↑(2*2^k:ℕ))) := by
      rw [show 2*r = 2*u + 2*2^k by omega]
      exact jump op h w (2*u) k i
    have left : run op x (2*u) i = run op y (2*u) i := by
      apply ih u lt
      intro s sub
      have eq := same (s+2^k) (by rw [decomp]; exact (lift_bits low sub).2)
      rw [show i+↑(2*r:ℕ)-↑(2*(s+2^k):ℕ) = i+↑(2*u:ℕ)-↑(2*s:ℕ) by omega] at eq
      exact eq
    have right : run op x (2*u) (i+↑(2*2^k:ℕ)) = run op y (2*u) (i+↑(2*2^k:ℕ)) := by
      apply ih u lt
      intro s sub
      rw [show i+↑(2*2^k:ℕ)+↑(2*u:ℕ) = i+↑(2*r:ℕ) by omega]
      exact same s (by rw [decomp]; exact (lift_bits low sub).1)
    rw [split x,split y,left,right]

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

private theorem binary (a p b q : Word)
    (first : (pair a p)[0]? = (pair b q)[0]?)
    (len : (pair a p).length = (pair b q).length) (t : BinaryTable 2)
    (r : ℕ) (hr : (pair a p).length+2 ≤ r)
    (hide : ∀ j : ℕ, j < (pair a p).length → (pair a p)[j]? ≠ (pair b q)[j]? →
      ∀ s : ℕ, 2*s+j+1 = r → (s &&& r) ≠ s) :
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
  · apply mask_run t.op skip
    intro s sub
    apply congrArg t.seed
    have sameAt (i : ℤ) (atSite : i = -(r:ℤ)+↑(2*r:ℕ)-↑(2*s:ℕ)) :
        symbolAt (pair a p) i = symbolAt (pair b q) i := by
      cases i with
      | negSucc _ => rfl
      | ofNat i =>
        cases i with
        | zero => rfl
        | succ j =>
          change (↑(j+1:ℕ):ℤ) = _ at atSite
          have e : (pair a p)[j]? = (pair b q)[j]? := by
            by_cases inside : j < (pair a p).length
            · exact Classical.byContradiction fun bad => hide j inside bad s (by omega) sub
            · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
          simp only [symbolAt,e]
    exact sameAt _ rfl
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

theorem same (x p q : List Bool)
    (len : (Complexity.pair x p).length = (Complexity.pair x q).length)
    (hide : ∀ j : ℕ, j < (Complexity.pair x p).length →
      (Complexity.pair x p)[j]? ≠ (Complexity.pair x q)[j]? →
      ∀ r : ℕ, (r = (Complexity.pair x p).length + 2 ∨
        r = ((Complexity.pair x p).length + 2)^2) →
      ∀ s : ℕ, 2*s + j + 1 = r → (s &&& r) ≠ s) :
    signature 2 (pair x p) = signature 2 (pair x q) := by
  have first : (pair x p)[0]? = (pair x q)[0]? := by
    have l := delimit_length x
    rw [pair,pair,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  change (inventory 2).map (fun c => c.answer (pair x p)) =
    (inventory 2).map (fun c => c.answer (pair x q))
  apply List.map_congr_left
  rintro ⟨d,m,t⟩ hm
  obtain ⟨⟨lo,hi⟩,u,v⟩ := mem_inventory.mp hm
  change 0 < m at u
  change m ≤ 2 at v
  change 0 < d at lo
  change d ≤ 2 at hi
  rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
  · exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))
  · have bound := Nat.pow_le_pow_right (show 0 < (pair x p).length+2 by omega) lo
    have radii : ((pair x p).length+2)^d = (pair x p).length+2 ∨
        ((pair x p).length+2)^d = ((pair x p).length+2)^2 := by
      rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl
      · exact Or.inl (Nat.pow_one _)
      · exact Or.inr rfl
    simp only [Probe.answer,radius,← len]
    exact congrArg Fin.val (binary x p x q first len t _ (by simpa using bound)
      (fun j hj ne => hide j hj ne _ radii))

end BarrierRoundTrip.MaskedCone

#print axioms BarrierRoundTrip.MaskedCone.mask_run
#print axioms BarrierRoundTrip.MaskedCone.same
