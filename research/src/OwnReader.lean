import FiniteNet
import OwnVerifier

/-!
# The same reader asks about its own fixed-length answer function

`n` is the formula length, `d` the prefix length. We do not claim that a
minimum graph is literally the compiled tape trace of the reader. The
pointwise test works on ANY implementation of the slice, including an actual
unrolling when supplied. Each audit is an ordinary, possibly longer, 3SAT word.
-/
namespace GateSelf.OwnReader
open PNP.Transfer (Reader Correct)

def slice (r : Reader) (n d : ℕ) (x : Vec (n+d)) : F :=
  let problem := List.ofFn fun i : Fin n => decide (x (Fin.castAdd d i) = 1)
  let pref := List.ofFn fun j : Fin d => decide (x (Fin.natAdd n j) = 1)
  if r.answers problem pref then 1 else 0

/-- Equality with the original reader, not just agreement with a second graph. -/
theorem direct {r : Reader} (hr : Correct r) {n d k : ℕ}
    (s : Site (n+d) 1 k) (graph : IsGraph (slice r n d) s.original) (a : Wire k) :
    r.answers ((s.challenge s.original.own).encode a) [] = true ↔
      ∃ x, (s.bypass a).run x 0 ≠ slice r n d x := by
  rw [s.own_question a hr]
  exact exists_congr fun x => by rw [graph x]

def Minimal {m : ℕ} (f : Vec m → F) (C : Net 1 m) :=
  IsGraph f C ∧ ∀ D : Net 1 m, IsGraph f D → C.cost ≤ D.cost

private theorem own_minimal {m : ℕ} {f : Vec m → F} {C : Net 1 m}
    (hc : Minimal f C) : Net.Minimum (Site.verified C.own) C := by
  refine ⟨C.own_solves,fun D hd => hc.2 D ?_⟩
  exact fun x => ((C.own_iff D).mp hd x).trans (hc.1 x)

/-- Each gate of a minimum implementation yields a negative bypass answer,
real sensitive inputs, and a terminating counterexample trace. -/
theorem self_interrogation {r : Reader} (hr : Correct r) (n d : ℕ) :
    ∃ C : Net 1 (n+d), Minimal (slice r n d) C ∧
      ∀ i : ℕ, i < C.cost → ∃ k, ∃ s : Site (n+d) 1 k,
        s.original = C ∧ s.pre.len = i ∧
        (∀ a : Wire k, r.answers ((s.challenge s.original.own).encode a) [] = true ∧
          ∃ x, (s.bypass a).run x 0 ≠ slice r n d x) ∧
        (∃ S, 4 ≤ S.card ∧ S.card ≤ n+d+i+2 ∧ s.Cert (Site.verified s.original.own) S) ∧
        (∃ m, ∃ t : s.QueryTrace (Site.verified s.original.own)
            ((s.challenge s.original.own).toFailureQuery hr) m,
           m ≤ k+2 ∧ ¬ ∃ b, s.MatchesRows t.row b) := by
  obtain ⟨C,hc,hle⟩ := min_graph (slice r n d)
  refine ⟨C,⟨hc,hle⟩,?_⟩
  intro i hi
  obtain ⟨k,s,rfl,hlen⟩ := Site.locate C i hi
  have hm := own_minimal (f:=slice r n d) (C:=s.original) ⟨hc,hle⟩
  have essential := s.of_minimum _ hm
  have all := (s.asks_itself _ hr).mp essential
  obtain ⟨S,bd,hs⟩ := (s.certificate_iff _ hm.1).mp essential
  rw [s.pre.registers,hlen] at bd
  refine ⟨k,s,rfl,hlen,fun a => ⟨all a,(direct hr s hc a).mp (all a)⟩,
    ⟨S,(s.corners _ S hs).1,bd,hs⟩,?_⟩
  obtain ⟨m,t,hb,term⟩ := s.self_search _ hm.1 ((s.challenge s.original.own).toFailureQuery hr)
  rcases term with ⟨a,_,_,ok,_⟩ | ⟨bad,_⟩
  · exact (essential ⟨a,ok⟩).elim
  · exact ⟨m,t,hb,bad⟩

/-- The quantifier order freezes the reader before either of the two lengths.
The existence of the finite minimum uses no unproved minimization algorithm. -/
theorem from_collapse (he : Complexity.P = Complexity.NP) :
    ∃ r : Reader, Correct r ∧ ∀ n d, ∃ C : Net 1 (n+d), Minimal (slice r n d) C ∧
      ∀ i : ℕ, i < C.cost → ∃ k, ∃ s : Site (n+d) 1 k,
        s.original = C ∧ s.pre.len = i ∧
        ∀ a : Wire k, r.answers ((s.challenge s.original.own).encode a) [] = true ∧
          ∃ x, (s.bypass a).run x 0 ≠ slice r n d x := by
  obtain ⟨r,hr⟩ := Site.reader_of_collapse he
  refine ⟨r,hr,?_⟩
  intro n d
  obtain ⟨C,hm,hc⟩ := self_interrogation hr n d
  refine ⟨C,hm,?_⟩
  intro i hi
  obtain ⟨k,s,hs,hl,ha,_⟩ := hc i hi
  exact ⟨k,s,hs,hl,ha⟩
end GateSelf.OwnReader
