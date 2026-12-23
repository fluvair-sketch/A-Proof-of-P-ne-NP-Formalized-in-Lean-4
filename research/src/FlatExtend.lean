import FlatSupply

/-! Keep an actual assignment at all three visible coordinates while selecting an omitted copy. Every window can be realized even if the source formula itself is inconsistent. -/
namespace KnotRoundTrip.Next.AnyTicket.Flat
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open Quartet (Window Four Obs four hub gateH gateY left right last)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {p : Key} {s : Sample} {U : Window}
theorem shaped (z : W) (p : Key) (j : ℕ) (a : i<4) :
    kind z (cell p j i)=(if i=0 then main 3 else mark (label z p j)) := by
  obtain ⟨h,r,t,w⟩ := at_cell p j a
  simp only [kind,not_lt.mpr h,dite_false,w,r,t]
theorem agrees (v : safe s (mark (label z p j))) {b : Key}
    (f : works z s b p j) (u : i<4) :
    supply z s b p j i=chart z s (cell p j i) := by
  obtain ⟨h,r,_,w⟩ := at_cell p j u
  have l := (gated v).1
  simp only [chart,shaped z p j u,showBit,not_lt.mpr h,w,r]
  interval_cases i <;> by_cases g : red p <;>
    simp [supply,f,Y,l,main,mark,bit,g]

def keeps (z : W) (s : Sample) (b : Key) (i : ℕ) :=
  freeAt b i ∧ draw z s b i=chart z s i
theorem one (v : safe s (kind z i)) :
    ∃ u : Fin 4, ∀ d, d≠u → keeps z s (choose s.1 d) i := by
  by_cases l : i<3
  · refine ⟨⟨i,by omega⟩,fun d t => ⟨fun _ => by omega,?_⟩⟩
    have q := keep_front s.1 d l (fun u => t (Fin.ext u))
    interval_cases i <;> exact q
  have a : 3 ≤ i := le_of_not_gt l
  have out : part i<4 := by unfold part;omega
  by_cases e : part i=0
  · have r : gate s.1 (home i) true true := ⟨fun _ => rfl,fun _ _ => rfl⟩
    obtain ⟨b,h⟩ := one_loss _ _ _ _ r
    refine ⟨b,fun d t => ⟨fun _ => (h d t).1.symm,?_⟩⟩
    simp [draw,l,supply,chart,showBit,e,kind,bit,main]
  rw [kind,dite_eq_right l,ite_eq_right e] at v
  obtain ⟨b,h⟩ := one_loss _ _ _ _ (gated v).2
  refine ⟨b,fun d t => ⟨fun _ => (h d t).1.symm,?_⟩⟩
  have q := agrees v (b:=choose s.1 d) (h d t).2 out
  rw [as_cell a] at q
  rw [draw,ite_eq_right l];exact q

theorem local_real (z : W) (U : Window) (t : Four) :
    compatibleWith z (Quartet.marks U) (table z U t) := by
  let S := Quartet.marks U
  let s := scheme z U t
  have f (i : ℕ) : ∃ u : Fin 4, ∀ d, d≠u → i∈S → keeps z s (choose s.1 d) i := by
    by_cases p : i∈S
    · obtain ⟨b,h⟩ := one ((allowed z p).1 t)
      exact ⟨b,fun d u _ => h _ u⟩
    exact ⟨0,fun _ _ h => (p h).elim⟩
  choose b k using f
  have n : S.card≤3 := Finset.card_le_three
  have l : (S.image b).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (Finset.card_image_le.trans n).trans_lt (by decide)
  obtain ⟨d,_,h⟩ := Finset.exists_mem_notMem_of_card_lt_card l
  have q (i : ℕ) (e : i∈S) := k i d (fun m => h (Finset.mem_image.mpr ⟨i,e,m.symm⟩)) e
  exact ⟨_,⟨_,serviced s z (choose s.1 d),fun i e => (q i e).1⟩,fun i e => (q i e).2⟩

end
end KnotRoundTrip.Next.AnyTicket.Flat
