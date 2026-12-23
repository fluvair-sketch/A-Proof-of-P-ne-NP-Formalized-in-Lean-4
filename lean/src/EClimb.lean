import EPad

/-! One genuine 3-CNF, one short actual witness, one fixed-length
encoding. Every table has its own upward step along this very path.
The OR of the menu also has an upward step. -/
namespace KnotRoundTrip.Next.Edge
open Complexity Complexity.SAT
open PNP.TriangleSimulation (Probe radius)
open Universal.Link (number steps)
open scoped Classical
noncomputable section

theorem first (R : W → Prop) (u w : W) (lo : ¬R u) (hi : R (u++w)) :
    ∃ a b t, u++w=a++b::t ∧ ¬R a ∧ R (a++[b]) := by
  induction w generalizing u with
  | nil => rw [List.append_nil] at hi;contradiction
  | cons b v ih =>
    by_cases mem : R (u++[b])
    · exact ⟨u,b,v,rfl,lo,mem⟩
    have same : u++b::v=u++[b]++v := by simp
    rw [same] at hi ⊢
    exact ih _ mem hi

def change (c : Probe) (x a : W) (b : Bool) :=
  (number c (word x a):Universal.Small.F)=6 ∧
  (number c (word x (a++[b])):Universal.Small.F)=1

theorem changed (c : Probe) (x a : W) (b : Bool) :
    change c x a b ↔ ¬Y c x a ∧ Y c x (a++[b]) := by
  have e : (number c (word x a):Universal.Small.F)=6 ↔ ¬Y c x a := by
    rw [readout,Universal.Link.invariant]
    by_cases h : c.answer (word x a)=1
    · rw [ite_eq_left h];exact iff_of_false (by decide +kernel) (not_not.mpr h)
    rw [ite_eq_right h];exact iff_of_true rfl h
  exact and_congr e Iff.rfl

def same_clock (c : Probe) (x a : W) (b : Bool) :=
  (word x a).length=4*x.length+6 ∧
  (word x (a++[b])).length=4*x.length+6 ∧
  steps c (word x a)=steps c (word x (a++[b])) ∧
  adjacent (word x a) (word x (a++[b])) (site x a b)

theorem even (c : Probe) {x a : W} (l : a.length≤x.length) (b : Bool) :
    same_clock c x a b := by
  have h := size (x:=x) (a:=a) (by omega)
  have g := size (x:=x) (a:=a++[b]) (by simp [l])
  exact ⟨h,g,by rw [steps,steps,radius,radius,h,g],flip l b⟩

def oneStep (c : Probe) (x w : W) :=
  ∃ a b t, w=a++b::t ∧ change c x a b ∧ same_clock c x a b

theorem link {c : Probe} (g : Good c) {x w : W} (hit : ThreeSAT.Witness x w)
    (no : ¬Y c x []) : oneStep c x w := by
  obtain ⟨a,b,t,e,l,r⟩ := first (Y c x) [] w no (g.lower _ _ hit)
  change w=a++b::t at e
  have len := ThreeSAT.witness_length_le _ _ hit
  rw [e,List.length_append,List.length_cons] at len
  exact ⟨a,b,t,e,(changed _ _ _ _).mpr ⟨l,r⟩,even c (by omega) _⟩

def Jump (p : Finset Probe) (k B : ℕ) :=
  ∃ x w : W, B≤x.length ∧ ThreeSAT.Witness x w ∧ w.length^k≤x.length ∧
    (∀ c∈p, oneStep c x w) ∧
    ∃ a b t, w=a++b::t ∧ (∀ c∈p, ¬Y c x a) ∧ (∃ c∈p, Y c x (a++[b]))

theorem menu (sep : P≠NP) (p : Finset Probe) (v : p.Nonempty) (h : ∀ c∈p, Good c)
    (k B : ℕ) : Jump p k B := by
  obtain ⟨x,w,l,tiny,y,no⟩ := all_miss k B sep p h
  refine ⟨x,w,l,tiny,y,fun c m => link (h c m) tiny (no c m),?_⟩
  obtain ⟨c,m⟩ := v
  let R := fun u => ∃ c∈p, Y c x u
  have z : ¬R [] := by rintro ⟨q,n,e⟩;exact no _ n e
  obtain ⟨a,b,t,e,u,j⟩ := first R [] w z ⟨c,m,(h _ m).lower _ _ tiny⟩
  exact ⟨a,b,t,e,fun q n mem => u ⟨q,n,mem⟩,j⟩

theorem stationary (e : P=NP) :
    ∃ c, Good c ∧ ∀ x a b, ¬change c x a b := by
  obtain ⟨c,g,ok⟩ := under_eq e
  refine ⟨c,g,fun x a b d => ?_⟩
  obtain ⟨n,t⟩ := (changed _ _ _ _).mp d
  exact n ((ok _ _).mpr (VerifierLift.Local.parent (u:=(x,a)) b ((ok _ _).mp t)))

theorem obstruction :
    (P≠NP ↔ ∀ c, Good c → ∃ x a b, change c x a b) ∧
    (P≠NP ↔ ∀ p : Finset Probe, p.Nonempty → (∀ c∈p, Good c) → ∀ k B, Jump p k B) := by
  have one (c : Probe) (_g : Good c) (j : Jump {c} 1 0) : ∃ x a b, change c x a b := by
    obtain ⟨x,w,_,_,_,all,_⟩ := j
    obtain ⟨a,b,_,_,hit,_⟩ := all c (Finset.mem_singleton_self _)
    exact ⟨x,a,b,hit⟩
  have back : (∀ c, Good c → ∃ x a b, change c x a b) → P≠NP := by
    intro h e
    obtain ⟨c,g,z⟩ := stationary e
    obtain ⟨x,a,b,y⟩ := h c g
    exact z _ _ _ y
  have lower : (∀ p : Finset Probe, p.Nonempty → (∀ c∈p, Good c) → ∀ k B, Jump p k B) →
      ∀ c, Good c → ∃ x a b, change c x a b := fun h c g =>
    one c g (h _ (Finset.singleton_nonempty c) (by simpa using g) _ _)
  exact ⟨⟨fun sep => lower (menu sep),back⟩,⟨menu,fun h => back (lower h)⟩⟩

theorem original : PNP.ArithmeticTransfer.SourceTransfer ↔
    ∀ c, Good c → ∃ x a b, change c x a b :=
  BarrierRoundTrip.Positive.Lap.r1_strength.trans obstruction.1

end
end KnotRoundTrip.Next.Edge
