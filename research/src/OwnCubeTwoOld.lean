import OwnCubeHornRow

/-! Every successful distinct-target KEEP reads at least two
different original words. A tape tag alone separates the second
word from the mandatory WORK, OUT query, even with clipped indices. -/
namespace CoastlineQ.Own.Cube.TwoOld
open Complexity
open KnotRoundTrip.Next Coast.Native
open Quant
open NativeJoin (prior heads letters Old)
noncomputable section

variable {P : Packet} {H : BoolInv 2 P.D.toTM.Q} {t : ℕ}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}

private theorem tags {b : Addr} {u y : Ink}
    (eq : query P.D P.w t m b u = query P.D P.w t m (heads m) y) :
    (∀ n, b 0 ≠ .out n) ∧ (∀ n, b 1 ≠ .work n) := by
  rw [Coast.Native.format,Coast.Native.format] at eq
  have line := (Coast.Native.two
    (by simp only [List.length_append,head_size,address_size]) eq).1
  obtain ⟨one,two⟩ := Coast.Native.two (by rw [address_size,address_size])
    (List.append_cancel_left line)
  constructor
  · intro n e
    rw [e] at one
    exact Bool.false_ne_true (List.cons.inj one).1.symm
  intro n e
  rw [e] at two
  exact Bool.false_ne_true (List.cons.inj two).1

/-- The selector is independent of the reader and all four symbols. -/
theorem select (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr)
    (inj : Function.Injective a) :
    ∃ f : Fin 2 → Fin 2 ⊕ Bool, StrictMono (fun i => rowIndex (f i)) ∧
      Function.Injective (fun i => extendAddr m a (f i)) ∧
      ∀ u y : Ink, query P.D P.w t m (fun i => extendAddr m a (f i)) u ≠
        query P.D P.w t m (heads m) y := by
  cases h : a 1 with
  | work n =>
    refine ⟨Sum.inl,fun _ _ lt => lt,inj,fun _ _ eq => ?_⟩
    exact (tags (P:=P) eq).2 n h
  | out n =>
    let f : Fin 2 → Fin 2 ⊕ Bool := Tickets.two (.inl 1) (.inr false)
    refine ⟨f,?_,?_,fun _ _ eq => (tags (P:=P) eq).1 n h⟩
    · intro i j lt
      fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by revert lt; decide)
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [f,Tickets.two,extendAddr,h] at eq ⊢

theorem another (old : prior H t m a v=true) (inj : Function.Injective a) :
    ∃ f : Fin 2 → Fin 2 ⊕ Bool, StrictMono (fun i => rowIndex (f i)) ∧
      Function.Injective (fun i => extendAddr m a (f i)) ∧
      H t m (fun i => extendAddr m a (f i)) (fun i => v (f i)) = true ∧
      query P.D P.w t m (fun i => extendAddr m a (f i)) (fun i => v (f i)) ≠
        query P.D P.w t m (heads m) (letters (v (.inr false)) (v (.inr true))) := by
  obtain ⟨f,mono,fresh,diff⟩ := select P t m a inj
  exact ⟨f,mono,fresh,NativeJoin.prior_at old f mono fresh,diff _ _⟩

end
end CoastlineQ.Own.Cube.TwoOld
#print axioms CoastlineQ.Own.Cube.TwoOld.select
#print axioms CoastlineQ.Own.Cube.TwoOld.another
