import EEncoding
import CTop

/-! Good requires only two already testable endpoints of a prefix:
a reported yes is safe, and any read-in witness is recognised.
Verification alone supplies a good table. Uniform complete prefix
information requires a stronger statement. -/
namespace KnotRoundTrip.Next.Edge
open Complexity Complexity.SAT PNP
open PNP.TriangleSimulation (Probe)
open LivePairs (yes)
open scoped Classical
noncomputable section

structure Good (c : Probe) : Prop where
  clock : 0<c.degree
  upper : ∀ x a, Y c x a → yes (x,a)
  lower : ∀ x a, ThreeSAT.Witness x a → Y c x a

theorem compile {L : Language} (quick : L∈P) :
    ∃ c : Probe, 0<c.degree ∧ ∀ x a, Y c x a ↔ pair x a ∈ L := by
  obtain ⟨c,d,h⟩ := VerifierLift.Single.engine (mem_P_preimage parse_fp quick)
  refine ⟨c,d,fun x a => ?_⟩
  rw [readout,h]
  simp [Set.mem_preimage,recover]

theorem nonempty : ∃ c : Probe, Good c ∧ ∀ x a, Y c x a ↔ ThreeSAT.Witness x a := by
  obtain ⟨c,d,h⟩ := compile ThreeSAT.pairLang_witness_mem_P
  have eq (x a) : Y c x a ↔ ThreeSAT.Witness x a := (h _ _).trans (mem_pairLang_pair _ _ _)
  exact ⟨c,⟨d,fun x a z => ⟨a,(eq _ _).mp z,List.prefix_rfl⟩,fun x a z => (eq _ _).mpr z⟩,eq⟩

theorem under_eq (e : P=NP) : ∃ c, Good c ∧ ∀ x a, Y c x a ↔ yes (x,a) := by
  have p : PrefixLanguage.language ∈ P := by rw [e];exact PrefixLanguage.mem_NP
  obtain ⟨c,d,h⟩ := compile p
  have eq (x a) : Y c x a ↔ yes (x,a) := (h _ _).trans (mem_pairLang_pair _ _ _)
  exact ⟨c,⟨d,fun x a z => (eq _ _).mp z,
    fun x a z => (eq _ _).mpr ⟨a,z,List.prefix_rfl⟩⟩,eq⟩

theorem sound {c : Probe} (g : Good c) {x : W} (h : Y c x []) : x∈ThreeSAT.language := by
  obtain ⟨a,v,_⟩ := g.upper _ _ h
  exact (ThreeSAT.mem_language_iff_witness _).mpr ⟨a,v⟩

theorem anchor {n : ℕ} (i : Fin n) : ThreeSAT.Witness (Needle.source i) (Needle.pref i) := by
  refine ⟨⟨Needle.form i,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (Needle.legal i)⟩
  · change (Needle.pref i).length≤(Needle.source i).length+1
    rw [Needle.length,Needle.width];omega
  simpa using (Needle.witness i i []).mpr rfl

theorem diagonal {n : ℕ} {c : Probe} (g : Good c) (i j : Fin n) :
    Y c (Needle.source i) (Needle.pref j) ↔ i=j := by
  constructor
  · intro v
    exact (Needle.label i j).mp (g.upper _ _ v)
  rintro rfl
  exact g.lower _ _ (anchor _)

theorem outside {c : Probe} (g : Good c) : ¬Compare.Eligible c := by
  intro inSet
  let n := c.size+1
  let a := fun i : Fin n => addr (Needle.source i) (Needle.pref i)
  have e (i j : Fin n) : a j=addr (Needle.source i) (Needle.pref j) := by
    simp [a,addr,Needle.length]
  have l (i : Fin n) : (a i).length=2*(12*n+40+2) := by
    simp only [a,addr,List.length_append,SAT.doubleBits_length,remaining,Needle.width,Needle.length]
    omega
  let probes := fun _ : Unit => c
  obtain ⟨i,h⟩ := Grid.uniform probes (fun _ => inSet) (@Needle.source n) a
    (fun _ _ => by rw [Needle.length,Needle.length]) (fun s t => (l s).trans (l t).symm) 1
    (by simp [Grid.volume,probes,n])
  have sub : (Finset.univ.filter fun j => ∀ u, (probes u).answer (pair (Needle.source i) (a j))=
      (probes u).answer (pair (Needle.source i) (a i)))⊆{i} := by
    intro j hj
    have same := (Finset.mem_filter.mp hj).2 ()
    rw [e i j,e i i] at same
    have t := (readout _ _ _).mp ((diagonal g i i).mpr rfl)
    have y : Y c (Needle.source i) (Needle.pref j) :=
      (readout _ _ _).mpr (same.trans t)
    exact Finset.mem_singleton.mpr ((diagonal g _ _).mp y).symm
  exact (not_lt_of_ge ((Finset.card_le_card sub).trans_eq (Finset.card_singleton _))) h

end
end KnotRoundTrip.Next.Edge
