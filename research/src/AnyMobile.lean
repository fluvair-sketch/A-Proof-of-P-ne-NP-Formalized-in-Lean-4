import AnyWindow
import AnyRead

/-! A consistent answer is available for every next three-position window, preserving every retained coordinate, on both polarities. A single coherent family over all windows is a different assertion, exactly equivalent here to satisfiability. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope (Request satisfied)
variable {p q : Key} {S U : Finset ℕ} {r : Request}
theorem support (f : onBoard z r) :
    test z r ↔ ∃ a, history z (pins r) a ∧ satisfied a r := by
  constructor
  · rintro ⟨p,h,e⟩
    obtain ⟨_,m,w⟩ := Fourth.exists_entry e
    exact ⟨_,⟨p,m,h⟩,w⟩
  rintro ⟨a,m,w⟩
  have n : (pins r).card≤3 := Finset.card_le_three
  obtain ⟨b,t,g,h,u,v⟩ := move m n
  rw [Finset.inter_self] at u v
  let y := Scope.save (buf z t) b
  have q : localRun z r t y := by
    refine ⟨copied g,(compatible (a:=a) ?_).mpr w⟩
    intro i k
    have l : i<(buf z t).length+1 := by
      have := f _ k
      simp only [buf,List.length_append];omega
    exact (Scope.stored _ _ l).trans (u i k)
  refine ⟨t,h,Fourth.can (S:=region z (pins r)) y q
    (by simp only [y,Scope.save,Assignment.ofFn_length]) (small_region _ n) ?_⟩
  intro i l u'
  have e : i<(buf z t).length+1 := by simpa only [Scope.save,Assignment.ofFn_length] using l
  unfold y
  rw [Scope.stored _ _ e,Scope.stored _ _ e,v i u']

theorem reading (l : i<(text z).length+1) (r : j<(text z).length+1)
    (s : k<(text z).length+1) :
    test z (query3 a i j k) ↔ compatibleWith z {i,j,k} a := by
  have f : onBoard z (query3 a i j k) := by
    simp only [onBoard,pins,query3,Finset.forall_mem_insert]
    exact ⟨l,r,fun t u => by rw [Finset.mem_singleton.mp u];exact s⟩
  rw [support f]
  refine exists_congr fun b => and_congr Iff.rfl ?_
  simp only [query3,satisfied,Finset.forall_mem_insert]
  simp
def across (z : W) (a : TotalAssignment) :=
  ∀ S : Finset ℕ, S.card≤3 → S⊆Finset.range ((text z).length+1) → compatibleWith z S a

theorem through (f : ok z a) (l : S.card≤3) : compatibleWith z S a := by
  obtain ⟨p,_,e⟩ := pick l f
  exact ⟨_,⟨p,trimmed f e,fun _ t => (e _ t).2.1⟩,fun _ t => preserve e t⟩

theorem table_same (e : across z a) : CNF.evalTotal a (Scope.back (middle z))=true := by
  rw [Scope.back,ite_eq_left (asked z),Scope.checks,read_width]
  intro i l
  obtain ⟨t,rfl⟩ := Scope.all_questions l
  rw [Scope.piece,read_width]
  split
  · rfl
  rename_i p
  rw [CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_true,Scope.denied]
  intro y
  apply p
  apply (flag t).mpr
  have on := at_row (z:=z) t
  rw [Scope.decoded] at on
  apply (support on).mpr
  have cap : pins (Scope.forget t)⊆Finset.range ((text z).length+1) := by
    have g := at_row (z:=z) t
    rw [Scope.decoded] at g
    exact fun _ l => Finset.mem_range.mpr (g _ l)
  obtain ⟨b,h,k⟩ := e _ (show (pins (Scope.forget t)).card≤3 from Finset.card_le_three) cap
  exact ⟨b,h,(compatible k).mpr y⟩
theorem section_iff (z : W) (a : TotalAssignment) : across z a ↔ ok z a := by
  refine ⟨fun q => (check ..).mp ?_,fun v _ l _ => through v l⟩
  rw [←exact_back z a];exact table_same q
theorem global_iff (z : W) : (∃ a, across z a) ↔ Tandem.test z := by
  rw [←yes,text,ThreeSAT.encode_mem_language_iff,
    and_iff_right (show (board z).Is3CNF from typed z _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  exact exists_congr fun a => (section_iff z a).trans (check z a).symm

theorem relocation (g : history z {0,1,2} a) (l : i<4) (j : ℕ) :
    let U : Finset ℕ := {0,1,cell (key a) j i}
    (∃ b, history z U b ∧ b 0=a 0 ∧ b 1=a 1) ∧
    ∀ b, history z U b → b 0=a 0 → b 1=a 1 → b 2≠a 2 := by
  intro U
  obtain ⟨b,h,t⟩ := shift g (show U.card≤3 from Finset.card_le_three)
  refine ⟨⟨b,h,t 0 (by simp [U]),t 1 (by simp [U])⟩,?_⟩
  rintro c ⟨p,f,k⟩ x y w
  obtain ⟨d,e,_⟩ := at_cell (key a) j l
  have q : key c=key a := Prod.ext x (Prod.ext y w)
  exact k _ (by simp [U] : cell (key a) j i∈U) d (e.trans (q.symm.trans f.1))

end
end KnotRoundTrip.Next.AnyTicket
