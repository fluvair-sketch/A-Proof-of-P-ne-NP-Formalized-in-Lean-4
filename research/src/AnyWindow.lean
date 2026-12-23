import AnyLocal

/-! Partial histories agree on all retained coordinates. An adversary may ask for new positions after seeing those coordinates. The same reply can be retained on the overlap while moving to a different omitted copy. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope (Request satisfied)
variable {p q : Key} {S U : Finset ℕ} {r : Request}
def history (z : W) (S : Finset ℕ) (a : TotalAssignment) :=
  ∃ p, partialOK z p a ∧ ∀ i∈S, freeAt p i
theorem restrict (v : history z U a) (sub : S⊆U) : history z S a := by
  obtain ⟨p,k,h⟩ := v
  exact ⟨_,k,fun _ l => h _ (sub l)⟩
theorem valid_marked (v : history z S a) (m : marked S q j) (l : j<Tandem.span z) :
    valid a z q j := by
  obtain ⟨i,t,k,rfl,rfl⟩ := m
  obtain ⟨p,f,h⟩ := v
  exact f.2 _ (h i t k) _ l

theorem one_old (v : history z S a) (i : ℕ) :
    ∃ b : Fin 4, ∀ d, d≠b → freeAt (choose (key a) d) i ∧
      (i∈S → keeps z a (choose (key a) d) i) := by
  by_cases f : i<3
  · refine ⟨⟨i,by omega⟩,fun d t =>
      ⟨fun _ => by omega,fun _ => ⟨fun _ => ?_,fun k => by omega,fun k => by omega⟩⟩⟩
    exact (keep_front _ _ f (fun g => t (Fin.ext g))).trans (old_front a f)
  by_cases g : i∈S ∧ row i<Tandem.span z
  · have r := valid_marked v (q:=home i) ⟨i,g.1,by omega,rfl,rfl⟩ g.2
    obtain ⟨b,w⟩ := one_loss _ _ _ _ r.1
    exact ⟨b,fun d h => ⟨fun _ => (w d h).1.symm,fun _ =>
      ⟨fun k => (f k).elim,fun _ => (w d h).1.symm,fun _ _ => (w d h).2⟩⟩⟩
  have r : gate (key a) (home i) true true := ⟨fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨b,w⟩ := one_loss _ _ _ _ r
  exact ⟨b,fun d h => ⟨fun _ => (w d h).1.symm,fun y =>
    ⟨fun k => (f k).elim,fun _ => (w d h).1.symm,fun _ k => (g ⟨y,k⟩).elim⟩⟩⟩

theorem thin_partial (v : history z S a) (w : ∀ i∈S, keeps z a p i) :
    partialOK z p (thin z S a p) := by
  refine ⟨selector ..,fun q g j l => ?_⟩
  by_cases m : marked S q j
  · have r : gate p q (a (cell q j 1)) (a (cell q j 2)) := by
      obtain ⟨i,h,t,rfl,rfl⟩ := m
      exact (w i h).2.2 t l
    simp only [valid,selector,kept_gate m (show 1<4 by decide),kept_gate m (show 2<4 by decide),
      kept_gate m (show 3<4 by decide),kept_data m]
    exact ⟨r,(valid_marked v m l).2⟩
  exact AnyTicket.idle g m

theorem move (v : history z S a) (h : U.card≤3) :
    ∃ b p, partialOK z p b ∧ (∀ i∈U, freeAt p i) ∧ (∀ i∈S ∩ U, b i=a i) ∧
      (∀ i, i∉region z (S ∩ U) → b i=blank p i) := by
  have r : history z (S ∩ U) a := restrict v Finset.inter_subset_left
  choose b wt using one_old r
  have l : (U.image b).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (Finset.card_image_le.trans h).trans_lt (by decide)
  obtain ⟨d,_,f⟩ := Finset.exists_mem_notMem_of_card_lt_card l
  let p := choose (key a) d
  have t (i : ℕ) (g : i∈U) := wt i d (fun m => f (Finset.mem_image.mpr ⟨i,g,m.symm⟩))
  have valid (i) (e : i∈S ∩ U) : keeps z a p i := (t i (Finset.mem_inter.mp e).2).2 e
  exact ⟨_,p,thin_partial r valid,fun _ e => (t _ e).1,fun _ e => preserve valid e,
    fun _ e => outside e⟩
theorem shift (v : history z S a) (h : U.card≤3) :
    ∃ b, history z U b ∧ ∀ i∈S ∩ U, b i=a i := by
  obtain ⟨b,p,w,e,r,_⟩ := move v h
  exact ⟨b,⟨p,w,e⟩,r⟩

def compatibleWith (z : W) (S : Finset ℕ) (a : TotalAssignment) :=
  ∃ b, history z S b ∧ ∀ i∈S, b i=a i
theorem project (v : compatibleWith z U a) (sub : S⊆U) :
    compatibleWith z S a := by
  obtain ⟨_,t,h⟩ := v
  exact ⟨_,restrict t sub,fun _ k => h _ (sub k)⟩
theorem mobile (v : compatibleWith z S a) (h : U.card≤3) :
    ∃ b, compatibleWith z U b ∧ ∀ i∈S ∩ U, b i=a i := by
  obtain ⟨_,t,k⟩ := v
  obtain ⟨_,r,w⟩ := shift t h
  exact ⟨_,⟨_,r,fun _ _ => rfl⟩,fun _ e => (w _ e).trans (k _ (Finset.mem_inter.mp e).1)⟩

end
end KnotRoundTrip.Next.AnyTicket
