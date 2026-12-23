/-
Read/write steps adapted from Complexitylib.Classes.P.FinsetDomain.Internal,
Copyright (c) 2026 Bolton Bailey. Released under Apache 2.0 license.
This version retains the exact transition count, before taking any supremum.
-/
module
public import Complexitylib.Classes.P.FinsetDomain.Internal
import all Complexitylib.Classes.P.FinsetDomain.Internal
public import Complexitylib.Models.TuringMachine.OutputSemantics
import Complexitylib.Models.TuringMachine.Internal

public section
namespace KnotRoundTrip.Time
open Complexity Complexity.TM Complexity.TM.FinsetDomain
abbrev Bits := List Bool
def cut (g : Bits → Bits) (S : Finset Bits) (x : Bits) := if x∈S then g x else []

def Exact (M : TM 0) (z w : Bits) :=
  ∀ t, M.ProducesInTime z w t ↔ z.length+w.length+3 ≤ t

theorem physical (g : Bits → Bits) (S : Finset Bits) (x : Bits) :
    Exact (lookupTM g S) x (cut g S x) := by
  obtain ⟨c0,s0,q0,cells,head,o0⟩ := lookup_initial_step g S x
  obtain ⟨c1,r1,q1,cells1,head1,o1⟩ :=
    lookup_read_loop g S x x.length 0 c0 (by omega) q0 cells head o0 (Nat.zero_le _)
  have blank : c1.input.read = Γ.blank := by
    rw [Tape.read,head1,cells1,Tape.init_ofBool_cells_ge x x.length le_rfl]
  obtain ⟨c2,s2,q2,o2⟩ := lookup_handoff_step g S x c1 q1 blank o1
  obtain ⟨c3,r3,halt,out⟩ := lookup_write_loop g S [] (cut g S x)
    (output_mem_suffixes_outputsFinset g S) c2 q2 o2
  have reach := reachesIn.step s0
    (reachesIn_trans (lookupTM g S) r1 (reachesIn.step s2 r3))
  have hit : (lookupTM g S).reachesIn (x.length+(cut g S x).length+3)
      ((lookupTM g S).initCfg x) c3 := by
    rw [show x.length+(cut g S x).length+3 =
      x.length+((cut g S x).length+1+1)+1 by omega]
    exact reach
  rw [List.nil_append] at out
  intro t
  constructor
  · rintro ⟨d,s,lim,path,stop,_⟩
    exact ((lookupTM g S).reachesIn_le_halt hit path stop).trans lim
  · intro lim
    exact ⟨c3,_,lim,hit,halt,out.hasOutput⟩

end KnotRoundTrip.Time
