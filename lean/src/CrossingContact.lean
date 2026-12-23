import CrossingHeader
import PickExact

/-! The last same-length YES rival is really encountered. Every large threshold admits a length with a genuine positive packet. The first tick eliminating the last rival is a fresh read of a bit inside the fixed owner header. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
def remains (M : TM j) (n t : ℕ) :=
  ∃ y∈Shore.Q, y.length=n ∧ samePast M (header M) y t
def turning (M : TM j) (n t : ℕ) := remains M n t ∧ ¬remains M n (t+1)
def fertile (n : ℕ) := ∃ y∈Shore.Q, y.length=n
theorem large_positive (N : ℕ) : ∃ n≥N, fertile n := by
  have h : 1024+28*N≤(Shore.Pick.page N).length := Shore.Pick.budget_floor _
  exact ⟨_,show N≤(Shore.Pick.page N).length by omega,_,Shore.Pick.admits N,rfl⟩

theorem spells {x y : Bits} (le : x.length≤y.length)
    (p : agrees x y (x.length+1)) : x <+: y := by
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem (by rw [List.length_take,min_eq_left le])
  intro i g f
  have b := p (i+1) (Nat.succ_lt_succ g)
  have r := g.trans_le le
  rw [tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem g,List.getElem?_eq_getElem r] at b
  change Γ.ofBool x[i]=Γ.ofBool y[i] at b
  rw [List.getElem_take]
  cases e : x[i] <;> cases d : y[i] <;> first | rfl | (rw [e,d] at b;contradiction)

theorem ended (M : TM j) (n B : ℕ) (a : (header M).length≤n)
    (v : arrival M (header M) ((header M).length+1) B)
    (no : ∀ y : Bits, header M <+: y → y.length=n → y∉Shore.Q) : ¬remains M n B := by
  rintro ⟨y,k,l,u⟩
  have p := (spatial _ _ _ _).mp u
  rw [(old_cross M _ v).1] at p
  have pre := spells (show (header M).length≤y.length by omega) p
  exact no y pre l k

theorem last_read (m : fertile n) (h : ¬remains M n t) :
    ∃ i<t, turning M n i := by
  have q : ∃ k, ¬remains M n k := ⟨t,h⟩
  have p : remains M n 0 := by
    obtain ⟨u,v,d⟩ := m
    exact ⟨u,v,d,fun _ b => False.elim (by omega)⟩
  have b := Nat.find_spec q
  have l := Nat.find_min' q h
  have k : 0<Nat.find q := Nat.pos_of_ne_zero (fun e => by rw [e] at b;exact b p)
  refine ⟨Nat.find q-1,by omega,not_not.mp (Nat.find_min q (by omega)),?_⟩
  rw [Nat.sub_add_cancel k];exact b

theorem shared_cut (d : M.DecidesInTime Shore.Q T) (w : BigO T (·^a)) :
    ∃ B N, (∀ z : Bits, header M <+: z →
      samePast M (header M) z B ∧ arrival M z ((header M).length+1) B) ∧
      (∀ n≥N, fertile n → ∃ i<B, turning M n i) := by
  obtain ⟨N,v⟩ := own d w
  obtain ⟨B,f⟩ := common_time d
  refine ⟨B,N+(header M).length,f,fun n l k => last_read k ?_⟩
  exact ended M n B (by omega) (f _ (List.prefix_refl _)).2
    (fun y a b => v y a (by omega))

theorem fresh (u : turning M n t) :
    arrival M (header M) (pos M (header M) t) t := by
  obtain ⟨⟨y,e,d,q⟩,no⟩ := u
  have v : ¬pos M (header M) t<extent M (header M) t := by
    intro p
    exact no ⟨y,e,d,(Elevator.Third.intersection ..).mp ((old_cell _ _ _ p).mpr q)⟩
  refine ⟨rfl,fun k l => ?_⟩
  rw [(fresh_cell _ _ v).1]
  exact (cover ..).mpr ⟨k,l,rfl⟩

end
end KnotRoundTrip.Next.Crossing
