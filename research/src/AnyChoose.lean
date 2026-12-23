import AnyBoard

/-! At most one selector choice is lost per physical pin, including a data pin, a private wire, and an arbitrary unused physical column. For simplicity the whole private row is preserved even for a single data pin. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {p : Key} {S : Finset ℕ}
def freeAt (p : Key) (i : ℕ) := 3 ≤ i → home i≠p
def keeps (z : W) (a : TotalAssignment) (p : Key) (i : ℕ) :=
  (i<3 → head p i=a i) ∧ freeAt p i ∧
    (3 ≤ i → row i<Tandem.span z →
      gate p (home i) (a (cell (home i) (row i) 1)) (a (cell (home i) (row i) 2)))

theorem cost_one (v : ok z a) (i : ℕ) :
    ∃ b : Fin 4, ∀ d, d≠b → keeps z a (choose (key a) d) i := by
  by_cases f : i<3
  · refine ⟨⟨i,by omega⟩,fun d t => ⟨fun _ => ?_,fun k => by omega,fun k => by omega⟩⟩
    exact (keep_front _ _ f (fun g => t (Fin.ext g))).trans (old_front a f)
  by_cases g : row i<Tandem.span z
  · obtain ⟨b,w⟩ := one_loss _ _ _ _ (v (home i) (row i) g).1
    exact ⟨b,fun d h => ⟨fun k => (f k).elim,fun _ => (w d h).1.symm,
      fun _ _ => (w d h).2⟩⟩
  have r : gate (key a) (home i) true true := ⟨fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨b,w⟩ := one_loss _ _ _ _ r
  exact ⟨b,fun d h => ⟨fun k => (f k).elim,fun _ => (w d h).1.symm,fun _ k => (g k).elim⟩⟩

theorem pick (small : S.card≤3) (u : ok z a) :
    ∃ p, (∃ d, p=choose (key a) d) ∧ ∀ i∈S, keeps z a p i := by
  choose b wt using cost_one u
  have l : (S.image b).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (Finset.card_image_le.trans small).trans_lt (by decide)
  obtain ⟨d,_,f⟩ := Finset.exists_mem_notMem_of_card_lt_card l
  refine ⟨_,⟨d,rfl⟩,fun i e => wt i d ?_⟩
  exact fun m => f (Finset.mem_image.mpr ⟨i,e,m.symm⟩)

def marked (S : Finset ℕ) (p : Key) (j : ℕ) :=
  ∃ i∈S, 3 ≤ i ∧ home i=p ∧ row i=j
def positions (z : W) (p : Key) (j : ℕ) :=
  (Finset.univ.image (fun i : Fin 4 => cell p j i.val)) ∪
  (Finset.univ.image (fun i : Fin 3 => data p (Fourth.letter z j i).var))
def region (z : W) (S : Finset ℕ) :=
  Finset.range 3 ∪ S.biUnion (fun i => positions z (home i) (row i))
theorem small_region (z : W) (h : S.card≤3) : (region z S).card≤24 := by
  have bound (q : Key) (j : ℕ) : (positions z q j).card≤7 := by
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
    simp
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_range]
  have b := Finset.card_biUnion_le_card_mul S (fun i => positions z (home i) (row i))
    7 (fun _ _ => bound _ _)
  omega

theorem includes (z : W) (h : i∈S) : i∈region z S := by
  by_cases n : i<3
  · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr n))
  exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_union.mpr
    (.inl (Finset.mem_image.mpr ⟨⟨part i,by unfold part;omega⟩,Finset.mem_univ _,as_cell (by omega)⟩))⟩))

end
end KnotRoundTrip.Next.AnyTicket
