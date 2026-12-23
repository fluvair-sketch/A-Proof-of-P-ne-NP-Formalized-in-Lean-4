import OwnBareCollision

/-! On the qualified negative side the unmodified circuit denies
all facts, so it passes every active transition. The neighbors
force mutually different transition objections. The same bit sites
are compulsory on this one fixed starting code. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Needle (Probe)
open scoped Classical
noncomputable section

variable {j k K : ℕ} (A : TM j) (x : Qualified A)

def Cold (K : ℕ) :=
  let p := Shore.page A x.val
  ∃ (D : Finset ℕ) (B : RawCircuit) (site : ℕ → ℕ) (G : ℕ → RawCircuit) (row : ℕ → Bits),
    2≤D.card ∧ p.length^3≤K*D.card ∧ D.card≤B.encode.length ∧
    Data A x.val D B site G row ∧
    Controls (Select.packet A x.val) (fun _ => False) B ∧
    (∀ i∈D, Shore.rawTest p B.encode (row i)=[true]) ∧
    ∀ F, Coast.uniformRow Shore.dom Shore.body Shore.width F →
      ∀ (σ : Type) (P : Probe σ Bits) (t : ℕ),
        P.answer B.encode t=some (F (pair p B.encode)) →
        (∀ i∈D, ∃ k, P.answer (G i).encode k=some (F (pair p (G i).encode))) →
        D.image site⊆P.used B.encode t ∧ D.card≤t

theorem cold (radius : Radius A x.val K (fun _ => False)) : Cold A x K := by
  obtain ⟨t,large,size,B,ok,off,all⟩ := radius
  let D := returnTimes A x.val t
  have pick (i : ℕ) : ∃ k C r, i∈D → Single A x.val B i k C r := by
    by_cases h : i∈D
    · obtain ⟨k,C,r,v⟩ := all _ h
      exact ⟨k,C,r,fun _ => v⟩
    exact ⟨0,[],[],fun e => (h e).elim⟩
  choose k C r g using pick
  have data : Data A x.val D B k C r := ⟨ok,g⟩
  have many : 2≤D.card := by
    have a : 3≤3*(j+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have m := Nat.mul_le_mul (Nat.mul_le_mul a large) (show 1≤t-1 by omega)
    have count := return_count A x.val t
    unfold D;omega
  exact ⟨D,B,k,C,r,many,size,data.density,data,off,
    fun i h => center_pass off (g i h).2.2.2.2,
    fun _ audit _ _ _ base replies => data.covers (Shore.no x.property) off audit base replies⟩

theorem qualified (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x → Cold A x K := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  have pos : 0<price A u p := by unfold price Plain.coeff;positivity
  obtain ⟨K,N,k,all⟩ := enough A _ u pos
  refine ⟨K,N,k,fun x l => ?_⟩
  obtain ⟨t,big,count,start,clock,pay⟩ := all x.val l
  have more : Plain.price A u p≤price A u p := by
    unfold price rate Plain.price Plain.coeff
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have low : (Plain.price A u p*(length A x+t+1))^2≤(length A x)^3 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ more) _).trans pay
  obtain ⟨f,run⟩ := Slice.initial_run A x active rep start low
  exact cold A x ⟨t,big,count,build A x.val _ rep start run (by omega) clock pay⟩

theorem time (h : Cold A x K) {F : Bits → Bits} {U : ℕ → ℕ} (M : TM k)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F) (run : M.ComputesInTime F U) :
    let p := Shore.page A x.val
    ∃ (B : RawCircuit) (D : Finset ℕ), original A x.val B ∧
      p.length^3≤K*D.card ∧ D.card≤B.encode.length ∧
      ∀ t f, M.reachesIn t (M.initCfg (pair p B.encode)) f → M.halted f →
        f.output.HasOutput (F (pair p B.encode)) → 2*p.length+3+D.card≤t := by
  obtain ⟨D,B,site,G,row,many,scale,len,data,_,_,must⟩ := h
  let p := Shore.page A x.val
  refine ⟨B,D,data.formed,scale,len,fun t f path stop out => ?_⟩
  let P := Needle.skip M p
  have center := Needle.skipped M p path stop out
  have atAll (i : ℕ) (_ : i∈D) : ∃ k, P.answer (G i).encode k=some (F (pair p (G i).encode)) :=
    ⟨_,Needle.computes_at M p run _⟩
  have l : D.card≤t-(2*p.length+3) := (must F audit _ P _ center atAll).2
  change 2*p.length+3+D.card≤t
  omega

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.qualified
#print axioms CoastlineQ.Own.Bare.time
