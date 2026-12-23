import QuantEarlyPrintWords

/-! Compile the bounded control trace and a calendar of constant letters.
There is one header clause per time and one guarded pair of slot checks per
span. A span is never expanded into its individual times. -/
namespace CoastlineQ.Quant.Early
open Complexity Complexity.TM KnotRoundTrip.Next.Coast
open scoped Classical
noncomputable section

variable {w H : ℕ} {D : TMDesc} {watch : Finset Native.Writable}
  {ctrl : ℕ → Native.Meta D.toTM.Q} {ink : ℕ → Native.Writable → Γ} {E : List Span}

private theorem clock (D : TMDesc) {j : ℕ} (bound : j < 2^w) (lower : Bool) :
    Tests D w (3*w+1) (fun t _ _ _ => if lower then j ≤ t else t ≤ j) := by
  refine ⟨Words.cmp lower 0 (Nat.toBits w j), ?_, ?_, ?_⟩
  · intro i hi
    have r := Words.shape hi
    rw [Nat.length_toBits] at r
    unfold Native.width
    omega
  · simpa only [Nat.length_toBits] using Words.cost lower 0 (Nat.toBits w j)
  intro t m a v fit
  have head (s : List Bool) :
      (Words.cmp lower 0 (Nat.toBits w j)).eval (Table.atBit (Nat.toBits w t ++ s)) = true ↔
        (if lower then j ≤ t else t ≤ j) := by
    simpa only [List.length_nil, List.nil_append, Nat.fromBits_toBits bound,
      Nat.fromBits_toBits fit.1] using
      Words.eval lower [] (Nat.toBits w t) (Nat.toBits w j) s (by simp [Nat.length_toBits])
  simp only [Native.format, Native.typedInvHeader, List.append_assoc]
  exact head _

private theorem header (d : D.w < w) {j : ℕ} (bound : j < 2^w)
    (m₀ : Native.Meta D.toTM.Q) (heads : Native.metaAtMost (2^w-1) m₀) :
    Tests D w (30*w+3) (fun t m _ _ => t = j ∧ m = m₀) := by
  refine ⟨Words.exactWord 0 (Native.typedInvHeader D w j m₀), ?_, ?_, ?_⟩
  · intro i hi
    have r := Words.exact_shape hi
    rw [Native.head_size] at r
    unfold Native.width
    omega
  · have r := Words.exact_cost 0 (Native.typedInvHeader D w j m₀)
    rw [Native.head_size] at r
    omega
  intro t m a v fit
  have ok : Native.NativeFits w j m₀ a := by
    have := Nat.two_pow_pos w
    obtain ⟨i, l, r⟩ := heads
    exact ⟨bound, by omega, by omega, by omega, fit.2.2.2.2⟩
  let tail := (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
    (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1))
  refine (Words.field [] (Native.typedInvHeader D w t m) tail
    (by simp only [Native.format, tail, List.nil_append, List.append_assoc])
    rfl (by rw [Native.head_size, Native.head_size])).trans ?_
  exact ⟨Native.fields d fit ok, by rintro ⟨rfl, rfl⟩; rfl⟩

private theorem control (d : D.w < w) (small : Small w H watch ctrl) (j : ℕ) (hj : j ≤ H) :
    Tests D w (64*(w+1)-1) (fun t m _ _ => t = j → m = ctrl j) := by
  have bound := lt_of_le_of_lt hj small.fits
  have eq : Tests D w (6*w+3) (fun t _ _ _ => t = j) := by
    apply ((clock D bound true).both (clock D bound false)).adjust (by omega)
    intro t m a v
    change (j ≤ t ∧ t ≤ j) ↔ t = j
    omega
  apply (eq.implies (header d bound (ctrl j) (small.heads j hj))).adjust (by omega)
  intro t m a v
  exact ⟨fun f h => (f h).2, fun f h => ⟨h, f h⟩⟩

private theorem address (D : TMDesc) (i : Fin 2) (c : Native.Writable)
    (bound : Native.addressAtMost (2^w-1) c) :
    Tests D w (6*w+9) (fun _ _ a _ => a i = c) := by
  let j := if i = 0 then 5*w else 6*w+1
  refine ⟨Words.exactWord j (Native.keepAddressBits w c), ?_, ?_, ?_⟩
  · intro p hp
    have r := Words.exact_shape hp
    rw [Native.address_size] at r
    unfold j at r
    unfold Native.width
    split at r <;> omega
  · have r := Words.exact_cost j (Native.keepAddressBits w c)
    rw [Native.address_size] at r
    omega
  intro t m a v fit
  let h := Native.typedInvHeader D w t m
  let tail := Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1)
  have place : ∃ pre suf, Native.query D w t m a v =
      pre ++ Native.keepAddressBits w (a i) ++ suf ∧ j = pre.length := by
    fin_cases i
    · exact ⟨h, Native.keepAddressBits w (a 1) ++ tail,
        by simp only [Native.format, h, tail, List.append_assoc]; rfl, (Native.head_size m).symm⟩
    refine ⟨h ++ Native.keepAddressBits w (a 0), tail, ?_, ?_⟩
    · simp only [Native.format, h, tail, List.append_assoc]; rfl
    change 6*w+1 = (h ++ Native.keepAddressBits w (a 0)).length
    rw [List.length_append, Native.address_size, show h.length = 5*w from Native.head_size m]
    omega
  obtain ⟨pre, suf, loc, off⟩ := place
  refine (Words.field pre (Native.keepAddressBits w (a i)) suf loc off
    (by rw [Native.address_size, Native.address_size])).trans ?_
  exact ⟨Native.addresses (fit.2.2.2.2 i) bound, fun e => congrArg _ e⟩

private theorem letter (D : TMDesc) (w : ℕ) (i : Fin 2) (b : Γ) :
    Tests D w 15 (fun _ _ _ v => v i = b) := by
  let j := if i = 0 then 7*w+2 else 7*w+4
  refine ⟨Words.exactWord j (Native.initialValueBits b), ?_, ?_, ?_⟩
  · intro p hp
    have r := Words.exact_shape hp
    rw [Native.val_size] at r
    unfold j at r
    unfold Native.width
    split at r <;> omega
  · simpa only [Native.val_size] using Words.exact_cost j (Native.initialValueBits b)
  intro t m a v _
  let h := Native.typedInvHeader D w t m ++
    (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1))
  have len : h.length = 7*w+2 := by
    simp only [h, List.length_append, Native.head_size, Native.address_size]
    omega
  have place : ∃ pre suf, Native.query D w t m a v =
      pre ++ Native.initialValueBits (v i) ++ suf ∧ j = pre.length := by
    fin_cases i
    · exact ⟨h, Native.initialValueBits (v 1),
        by simp only [Native.format, h, List.append_assoc]; rfl, len.symm⟩
    refine ⟨h ++ Native.initialValueBits (v 0), [], ?_, ?_⟩
    · simp only [Native.format, h, List.append_nil, List.append_assoc]; rfl
    change 7*w+4 = (h ++ Native.initialValueBits (v 0)).length
    rw [List.length_append, Native.val_size, len]
  obtain ⟨pre, suf, loc, off⟩ := place
  refine (Words.field pre (Native.initialValueBits (v i)) suf loc off
    (by rw [Native.val_size, Native.val_size])).trans ?_
  exact ⟨fun e => Native.symbols e, fun e => congrArg _ e⟩

private def respects (D : TMDesc) (e : Span) : Check D :=
  fun t _ a v => e.lo ≤ t ∧ t ≤ e.hi → ∀ i, a i = e.cell → v i = e.letter

private theorem interval (small : Small w H watch ctrl) (cal : Calendar H watch ink E)
    (e : Span) (he : e ∈ E) : Tests D w (64*(w+1)-1) (respects D e) := by
  obtain ⟨ord, hi, mem, _⟩ := cal.sound e he
  have h := lt_of_le_of_lt hi small.fits
  have active := (clock D (lt_of_le_of_lt ord h) true).both (clock D h false)
  have slot (i : Fin 2) :=
    (address D i e.cell (small.loc e.cell mem)).implies (letter D w i e.letter)
  apply (active.implies ((slot 0).both (slot 1))).adjust (by omega)
  intro t m a v
  constructor
  · intro f time i
    fin_cases i
    · exact (f time).1
    exact (f time).2
  exact fun f time => ⟨f time 0, f time 1⟩

theorem render {D : TMDesc} {w H : ℕ} {watch : Finset Native.Writable}
    {ctrl : ℕ → Native.Meta D.toTM.Q} {ink : ℕ → Native.Writable → Γ} {E : List Span}
    (d : D.w < w) (small : Small w H watch ctrl) (cal : Calendar H watch ink E) :
    ∃ G : BoolFormula, (∀ i ∈ G.vars, i < Native.width w) ∧ G.size ≤ 512*(H+1)*(w+1) ∧
      ∀ t m (a : Native.Addr) (v : Native.Ink), Native.NativeFits w t m a →
        (G.eval (Table.atBit (Native.query D w t m a v)) = true ↔
          Matches H watch ctrl ink t m a v) := by
  change Tests D w (512*(H+1)*(w+1)) (Matches H watch ctrl ink)
  have time := Tests.collect (D := D) (List.range (H+1)) (fun j t m _ _ => t = j → m = ctrl j)
    (fun j hj => control d small j (Nat.le_of_lt_succ (List.mem_range.mp hj)))
  have cells := Tests.collect E (respects D) (interval small cal)
  apply (time.both cells).adjust
  · have count : H+1 + E.length ≤ 5*(H+1) := by
      have := cal.size
      have := small.card
      omega
    have sum := Nat.mul_le_mul_left (w+1) count
    rw [Nat.mul_add, Nat.mul_left_comm (w+1) 5 (H+1)] at sum
    have pos : 0 < (w+1)*(H+1) := Nat.mul_pos (Nat.succ_pos w) (Nat.succ_pos H)
    rw [List.length_range, show 64*(w+1)-1+1 = 64*(w+1) by omega,
      Nat.mul_assoc 64 (w+1) (H+1), Nat.mul_assoc 64 (w+1) E.length,
      Nat.mul_assoc 512, Nat.mul_comm (H+1) (w+1)]
    omega
  intro t m a v
  constructor
  · rintro ⟨controlAt, letters⟩ ht
    refine ⟨controlAt t (List.mem_range.mpr (Nat.lt_succ_of_le ht)) rfl, ?_⟩
    intro i watched
    obtain ⟨e, he, atCell, lo, hi⟩ := cal.cover t ht (a i) watched
    have agrees := letters e he ⟨lo, hi⟩ i atCell.symm
    have sound := (cal.sound e he).2.2.2 t lo hi
    rw [atCell] at sound
    exact agrees.trans sound.symm
  intro matched
  constructor
  · rintro j hj rfl
    exact (matched (Nat.le_of_lt_succ (List.mem_range.mp hj))).1
  intro e he active i atCell
  obtain ⟨_, hi, watched, sound⟩ := cal.sound e he
  have read := (matched (active.2.trans hi)).2 i (by rw [atCell]; exact watched)
  rw [atCell] at read
  exact read.trans (sound t active.1 active.2)

end
end CoastlineQ.Quant.Early
#print axioms CoastlineQ.Quant.Early.render
