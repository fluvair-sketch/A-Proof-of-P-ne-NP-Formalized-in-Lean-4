import VLCrossAffine

/-!
All two-state operations, with arbitrary positive clock degrees,
can be included for free in the bounded-rank argument: their single
parity tag has at most two values. Absorbing rules of any order are
also covered if the initialization contains an absorbing state.
-/
namespace VerifierLift.Cross
noncomputable section
open scoped Classical
open PNP.TriangleSimulation
open DefectTensor (Axis)
variable {d n : ℕ}

theorem two (t : BinaryTable 2) (pos : 0<d) (n : ℕ) :
    channel (tape n) (Probe.mk d 2 t)≤2 := by
  let p : Probe := ⟨d,2,⟨fun a b => a+b,t.seed⟩⟩
  have nice : weak p :=
    affine p (fun i : Fin 2 => i) Function.injective_id
      (AddMonoidHom.id _) (AddMonoidHom.id _) 0 (by intro i j;exact (add_zero _).symm)
  have law : Binary.Split p.table.op 0 := by
    have eq : ∀ a b c : Fin 2, a+b+(b+c)=a+c+0 := by decide
    exact eq
  obtain ⟨R,g⟩ := nice
  let a : Axis n := fun _ => false
  refine (through (r:=segment (tape n) (Probe.mk d 2 t)) (fun b => returnAt p a b) ?_).trans_eq
    (Fintype.card_fin _)
  intro i j k h
  have rx := g.transfer _ _ _ _ (quadrangle p g a i j k) h
  have le (u v : Axis n) : (tape n u v).length+2 ≤ radius d (tape n u v) :=
    Binary.extent (pairAt u v) pos
  have ans (t' : Axis n) : 0 < radius d (tape n i t') := by have := le i t';omega
  change apex p.table.op (radius d (tape n i j)) (initial t.seed (tape n i j)) =
      apex p.table.op (radius d (tape n i k)) (initial t.seed (tape n i k)) at rx
  rw [Binary.split_apex law _ (ans j),Binary.split_apex law _ (ans k),add_zero,add_zero] at rx
  have head : Binary.first (pairAt i j)=Binary.first (pairAt i k) := rfl
  exact congrArg Fin.val (Binary.common (u:=pairAt i j) (v:=pairAt i k)
    (le i j) (le i k) head t rx)

def absorbing (p : Probe) :=
  ∃ z : Fin p.size, (∃ b, p.table.seed b=z) ∧
    ∀ a, p.table.op z a=z ∧ p.table.op a z=z

theorem hit {A : Type} (op : A → A → A) (z : A)
    (absorb : ∀ a, op z a=z ∧ op a z=z)
    (s : ℕ) (row : Row A (1+s)) (h : ∃ i, row i=z) :
    shrink op 1 s row 0=z := by
  induction s with
  | zero =>
    obtain ⟨i,e⟩ := h
    rwa [shrink,show (0:Fin 1)=i from Subsingleton.elim _ _]
  | succ s ih =>
    obtain ⟨i,e⟩ := h
    rw [shrink]
    apply ih
    by_cases le : i.val<1+s
    · let j : Fin (1+s) := ⟨i.val,le⟩
      refine ⟨j,?_⟩
      rw [merge,show j.castSucc=i by rfl,e]
      exact (absorb _).1
    · let j : Fin (1+s) := ⟨s,by omega⟩
      refine ⟨j,?_⟩
      have eq : j.succ=i := Fin.ext (by change s+1=i.val;omega)
      rw [merge,eq,e]
      exact (absorb _).2

theorem constant {p : Probe} (pos : 0<p.degree) (dead : absorbing p) (n : ℕ) :
    channel (tape n) p≤1 := by
  obtain ⟨z,⟨b,e⟩,law⟩ := dead
  have val (i j : Axis n) : segment (tape n) p i j=z.val := by
    let r := radius p.degree (tape n i j)
    have bound : (Binary.raw (pairAt i j)).length+2≤r := Binary.extent _ pos
    obtain ⟨a,l,u,t⟩ := Binary.occurs _ bound b
    apply congrArg Fin.val
    apply hit _ z law
    let loc : Fin (1+2*r) := ⟨(a+(r:ℤ)).toNat,by omega⟩
    have loc' : -(r:ℤ)+(loc.val:ℤ)=a := by unfold loc;dsimp;omega
    refine ⟨loc,?_⟩
    change p.table.seed (symbolAt (Binary.raw (pairAt i j)) (-(r:ℤ)+(loc.val:ℤ)))=z
    rw [loc',t,e]
  exact (through (r:=segment (tape n) p) (fun _ => ()) (fun i j k _ =>
    (val i j).trans (val i k).symm)).trans_eq Fintype.card_unit

def elementary (p : Probe) :=
  0<p.degree ∧ (p.size≤2 ∨ weak p ∨ absorbing p)

theorem per_table {p : Probe} (h : elementary p) (n : ℕ) : channel (tape n) p≤p.size := by
  have p0 : 0<p.size := lt_of_le_of_lt (Nat.zero_le _) (p.table.seed 0).isLt
  obtain ⟨pos,l|w|a⟩ := h
  · rcases p with ⟨d,m,t⟩
    change m≤2 at l
    change 0<m at p0
    rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
    · refine (through (r:=segment (tape n) ⟨d,1,t⟩) (fun _ => ()) ?_).trans_eq Fintype.card_unit
      exact fun i j k _ => congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))
    · exact two t pos n
  · exact bounded w n
  · exact (constant pos a n).trans p0

theorem product_bound (cs : List Probe) (h : ∀ c∈cs, elementary c) (n : ℕ) :
    cost cs (tape n)≤(cs.map Probe.size).prod := by
  induction cs with
  | nil => exact le_rfl
  | cons c l ih =>
    exact Nat.mul_le_mul (per_table (h c List.mem_cons_self) n)
      (ih (fun a mem => h _ (List.mem_cons_of_mem _ mem)))

theorem many (cs : List Probe) (h : ∀ c∈cs, elementary c) (n : ℕ) :
    (2^n)^2≤(2^n+(mixed cs n).card)*(cs.map Probe.size).prod :=
  (trade cs n).trans (Nat.mul_le_mul_left _ (product_bound cs h n))

theorem loss (cs : List Probe) (h : ∀ c∈cs, elementary c)
    (room : (cs.map Probe.size).prod < 2^n) :
    ∃ s t : Axis n, LivePairs.yes (pairAt s s) ∧ ¬LivePairs.yes (pairAt s t) ∧
      report cs (tape n) s t=report cs (tape n) s s := by
  have ne : (mixed cs n).Nonempty := by
    by_contra emp
    have q := many cs h n
    rw [Finset.not_nonempty_iff_eq_empty.mp emp,Finset.card_empty,add_zero,pow_two] at q
    exact not_lt_of_ge q (Nat.mul_lt_mul_of_pos_left room (by positivity))
  obtain ⟨⟨s,t⟩,p⟩ := ne
  obtain ⟨eq,apart⟩ := (same _ _).mp p
  exact ⟨s,t,(labels _ _).mpr rfl,mt (labels _ _).mp apart,eq⟩

end
end VerifierLift.Cross
