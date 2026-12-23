import OwnSweepBasic

/-! Exchange of a single head letter against all low-price
candidates. There are four old addresses (including the two
mandatory heads). The price only pays for the union at one point,
not the length of the sweep. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Backward AllBack
open Tickets (Slot two)
open NativeJoin (Old prior)
open scoped Classical
noncomputable section

variable {P : Packet} {t b k n B : ℕ} {m : Meta P.D.toTM.Q} {a : Addr}
  {S : Set Bits} {w : Old}

def facts (P : Packet) (S : Set Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (w : Old) :=
  ∀ i j : Slot, extendAddr m a i≠extendAddr m a j →
    query P.D P.w t m (two (extendAddr m a i) (extendAddr m a j)) (two (w i) (w j))∈S

theorem premises (h : facts P S t m a w) : prior (view P S) t m a w=true := by
  apply Tickets.build
  exact fun i j _ ne => (see P S _ _ _ _).mpr (h i j ne)

def possible (P : Packet) (S : Set Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr)
    (V : Γ → Old) (E : Γ → Prop) := ∃ g, E g ∧ facts P S t m a (V g)

private def letters : Finset Γ := {.start,.blank,.zero,.one}
private def slots : Finset Slot := {.inl 0,.inl 1,.inr false,.inr true}

private theorem slot_mem (i : Slot) : i∈slots := by
  cases i with
  | inl j => fin_cases j <;> simp [slots]
  | inr d => cases d <;> simp [slots]

private theorem item (g : Γ) : g∈letters := by cases g <;> simp [letters]

def factor : ℕ := (letters ×ˢ slots ×ˢ slots).card

theorem exchange {D : RawCircuit} (V : Γ → Old) (E : Γ → Prop)
    (base : candidate P D) (short : D.length≤k*(P.w+1)) (clk : P.w=2*n+3)
    (budget : (rate k factor 0*total n b b)^2≤B)
    (each : ∀ C, candidate P C → Contest.penalty n C.encode.length≤B →
      possible P (allowed C) t m a V E) :
    possible P (jointly P b) t m a V E := by
  let render := fun (v : Γ × Slot × Slot) => query P.D P.w t m
    (two (extendAddr m a v.2.1) (extendAddr m a v.2.2)) (two (V v.1 v.2.1) (V v.1 v.2.2))
  let U := (letters ×ˢ slots ×ˢ slots).image render
  have size : U.card≤factor*(b+1)^5 :=
    Finset.card_image_le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨C,good,bound,_,all⟩ := pool base U b
  have pay : Contest.penalty n C.encode.length≤B := by
    have p := AllBack.price (b:=b) short clk size (show 0≤0*((P.w+1)+(b+1)^5) from Nat.zero_le _)
    rw [Nat.add_zero] at p
    refine (AllBack.charge clk good.1).trans ((Nat.pow_le_pow_left ?_ 2).trans budget)
    exact (Nat.mul_le_mul_left 8192 (Nat.add_le_add_right (Nat.add_le_add_right bound n) 1)).trans p
  obtain ⟨g,ok,yes⟩ := each C good pay
  refine ⟨g,ok,fun i j ne => ?_⟩
  have h : render (g,i,j)∈U := Finset.mem_image.mpr
    ⟨(g,i,j),Finset.mem_product.mpr ⟨item g,Finset.mem_product.mpr ⟨slot_mem i,slot_mem j⟩⟩,rfl⟩
  exact all _ h ⟨t,m,_,_,rfl⟩ (yes i j ne)

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.premises
#print axioms CoastlineQ.Own.Sweep.exchange
