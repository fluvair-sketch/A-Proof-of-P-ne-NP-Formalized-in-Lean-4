import FenceGraph

/-! On a mismatch ONE of the vertices selected by its two local
bits sees all other vertices. The straight-line contraction is
inside the geometric realization of the flag complex. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {m i j k : ℕ} {u v : Data} {G : Graph}

open Flags (simplex mass)
def vertex (i : ℕ) : Space := fun j => if j=i then 1 else 0
theorem inside (h : i<G.size) : vertex i∈simplex G := by
  refine ⟨⟨⟨fun j => ?_,fun j l => ite_eq_right (by omega)⟩,fun a l b r e => ?_⟩,?_⟩
  · unfold vertex Flags.unit;split <;> simp
  · by_cases p : a=i
    · exact .inr (ite_eq_right (by intro t;rw [p,t,G.loop] at e;contradiction))
    exact .inl (ite_eq_right p)
  simp [mass,vertex,h]

theorem segment {p : Space} (h : cone G i) (u : p∈simplex G) (t : I) :
    Chambers.Geo.line p (vertex i) t∈simplex G := by
  have v := inside h.1
  obtain ⟨a,m⟩ := Chambers.Geo.along u.1.1.1 v.1.1.1 t
  refine ⟨⟨⟨a,fun j l => (m _ ((u.1.1.2 j l).trans (v.1.1.2 j l).symm)).trans
      (u.1.1.2 j l)⟩,fun j l k r e => ?_⟩,?_⟩
  · have f : j≠i := by intro b;subst j;rw [(h.2 _).1] at e;contradiction
    have g : k≠i := by intro b;subst k;rw [(h.2 _).2] at e;contradiction
    exact (u.1.2 j l k r e).imp
      (fun s => (m _ (s.trans (ite_eq_right f).symm)).trans s)
      (fun s => (m _ (s.trans (ite_eq_right g).symm)).trans s)
  have b := u.2
  have c := v.2
  unfold mass at b c
  change (∑ j∈range G.size, ((1-(t:ℝ))*p j+(t:ℝ)*vertex i j))=1
  rw [sum_add_distrib,←mul_sum,←mul_sum,b,c]
  ring

theorem retract (p : cone G i) : ContractibleSpace ↥(simplex G) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_,inside p.1⟩,Flags.sweep (fun a => Chambers.Geo.line a.2.val (vertex i) a.1)
    (Flags.line_c (continuous_subtype_val.comp continuous_snd) continuous_const continuous_fst)
    (fun q => segment p q.2.2 q.1)
    (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)⟩

theorem contract (a : ¬same m u v) : ContractibleSpace ↥(simplex (graph m u v)) := by
  obtain ⟨_,t⟩ := opened a
  exact retract t

theorem discrete (h : isolated G) {p : Space} (t : p∈simplex G) : p 0=0 ∨ p 0=1 := by
  by_cases l : p 0=0
  · exact .inl l
  right
  have z (j) (b : j∈range G.size) (v : j≠0) : p j=0 := by
    have e := mem_range.mp b
    exact (h j e v).elim (fun a => (t.1.2 _ G.pos _ e a).resolve_left l)
      (fun a => (t.1.2 _ e _ G.pos a).resolve_right l)
  exact (sum_eq_single_of_mem 0 (mem_range.mpr G.pos) z).symm.trans t.2

theorem split (t : 0<m) (p : same m u v) : ¬IsPreconnected (simplex (graph m u v)) := by
  intro h
  let G := graph m u v
  have one : 1<G.size := by change 1<4*m+1;omega
  have b : (1/2:ℝ)∈Set.Icc (vertex 1 0) (vertex 0 0) := by norm_num [vertex]
  obtain ⟨x,l,k⟩ := h.intermediate_value (inside one) (inside G.pos)
    (continuous_apply 0).continuousOn b
  have e := discrete (blocked p) l
  change x 0=1/2 at k
  rw [k] at e;norm_num at e

end
end KnotRoundTrip.Next.Fence
