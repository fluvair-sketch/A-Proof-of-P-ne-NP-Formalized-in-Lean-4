import TClock

/-! The earlier probe restriction now forces many *valid canonical*
misses on the guarded family. It is not required that preprocessing
have a constant output length. It is required to act separately on
the row and on the supplied address. -/
namespace KnotRoundTrip.Next.Fan
open Complexity BarrierRoundTrip
open Stars (W)
open Register (Gate)
open PNP.TriangleSimulation (Probe)
open Thread (Built)
open Plain (sound)
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {g : W → W}

def pattern (q : J → Probe) (F G : W → W) (t : ℕ) :=
  ∃ (v : Row t) (p : Plan t), ∀ g : W → W, (∀ x, Built x (g x)) →
    ∀ d : Gate, (∀ x, sound x (g x) (d x)) →
      Cost.respects q F G (input v p) (d (input v p)) → substantial g d v p

theorem probes (q : J → Probe) (e : ∀ j, Compare.Eligible (q j)) (F G : W → W)
    {t M N : ℕ} (pos : 0<t)
    (fm : ∀ (v : Row t) (p : Plan t), (F (input v p)).length≤M)
    (gn : ∀ v : Row t, (G (label v)).length≤N)
    (room : (M+1)*(N+1)*Grid.volume q*(4*t)<2^t) : pattern q F G t := by
  let ref := fun n => List.replicate n false
  choose key lookup using fun (m : ℕ) j => Grid.encode (q j) (e j) (ref m)
  let I := (Fin (M+1) × Fin (N+1)) × Grid.Code q
  let attr := fun n (w : Row t) => (fun j => key n j (G (label w)) : Grid.Code q)
  let sets := fun a : I => Finset.univ.filter fun w : Row t =>
    (G (label w)).length=a.1.2.val ∧ attr a.1.1.val w=a.2
  have size : Fintype.card I*(4*t)<2^t := by
    unfold I
    rwa [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Grid.count]
  obtain ⟨v,p,h⟩ := winner pos sets size
  refine ⟨v,p,fun g b d s c => h g b d s ?_⟩
  let x := input v p
  let m := (F x).length
  let a : I := ((⟨m,Nat.lt_succ_of_le (fm v p)⟩,⟨_,Nat.lt_succ_of_le (gn v)⟩),attr m v)
  refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩,fun w u => ?_⟩
  obtain ⟨len,eq⟩ := (Finset.mem_filter.mp u).2
  have ok (z : Row t) : label z∈Thread.ports x := by
    have l : (label z).length=Shores.span (input z p) := (highest (make z p)).1.1
    rw [Thread.allowed,l,Shores.span,Shores.span,long,long]
  refine (c _ (ok w) _ (ok v) (fun j => ?_)).trans (honest b s v p)
  exact lookup m j _ _ _ List.length_replicate len (congrFun eq j)

theorem actual (q : J → Probe) (e : ∀ j, Compare.Eligible (q j))
    {F G : W → W} (fp : F∈FP) (gp : G∈FP) :
    ∃ B, ∀ r≥B, pattern q F G (Tape.level r) := by
  obtain ⟨u,f⟩ := Cobham.output_length_poly_of_mem_FP fp
  obtain ⟨v,j⟩ := Cobham.output_length_poly_of_mem_FP gp
  have z : UnaryFn (fun w : W => Tape.level w.length) := Wide.index_fp
  have w : UnaryFn (fun x : W => width (Tape.level x.length)) :=
    (z.add (UnaryFn.const 1)).add ((UnaryFn.const 8).mul z)
  have d : UnaryFn (fun x : W => count (Tape.level x.length)) := ((UnaryFn.const 4).mul z).mul w
  have l : UnaryFn (fun x : W => longSize (count (Tape.level x.length))) :=
    ((((UnaryFn.const 120).mul (d.pow_const 3)).add ((UnaryFn.const 980).mul (d.pow_const 2))).add
      ((UnaryFn.const 884).mul d)).add (UnaryFn.const 204)
  have col := ((UnaryFn.const 2).mul l).add (UnaryFn.const 6)
  have cap := (((((Wide.eval l u).add (UnaryFn.const 1)).mul
    ((Wide.eval col v).add (UnaryFn.const 1))).mul (UnaryFn.const (Grid.volume q))).mul
    ((UnaryFn.const 4).mul z)).add (UnaryFn.const 1)
  obtain ⟨B,h⟩ := VerifierLift.Anchor.reserve cap
  refine ⟨B+1,fun r lo => ?_⟩
  let t := Tape.level r
  have pos : 0<t := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  let a := longSize (count t)
  let M := u.eval a
  let N := v.eval (2*a+6)
  refine probes q e F G (M:=M) (N:=N) pos (fun y p => (f _).trans_eq ?_)
    (fun y => (j _).trans_eq ?_) ?_
  · rw [long]
  · let p : Plan t := fun _ => ⟨0,by omega⟩
    have s : (label y).length=Shores.span (input y p) := (highest (make y p)).1.1
    rw [s,Shores.span,long]
  have l' := h (List.replicate r true) (by rw [List.length_replicate];omega)
  simp only [List.length_replicate,VerifierLift.Anchor.count] at l'
  exact lt_of_lt_of_le (show (M+1)*(N+1)*Grid.volume q*(4*t)<2^(r*r) from l')
    (Nat.pow_le_pow_right (by decide) (by unfold Tape.level;omega))

end
end KnotRoundTrip.Next.Fan
