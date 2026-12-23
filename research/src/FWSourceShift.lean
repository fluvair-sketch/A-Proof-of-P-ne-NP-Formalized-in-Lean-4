import FWSourceScale
import OwnCubeOriginSix

/-! A constant shift suffices to retain quadratically many mandatory
    rows.  The machine and the archival process precede the choice of
    scale. The physical page length is still a fixed multiple of 2^u. -/
namespace FinalWeave.SourceShift
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own
open CoastlineQ.Own.Cube (forcedSet)
open CoastlineQ.Own.Cube.Bundle (Record Process Output)
open PNP.Weaving (Supply)
open PNP.Replay (Slot)
noncomputable section

private theorem enough {C J u h : ℕ} (strict : C < J)
    (floor : (J*2^u)^6 ≤ C*h) :
    (2^(3*u))^2+1 ≤ h := by
  have square : ((2:ℕ)^(3*u))^2 = (2^u)^6 := by
    rw [←pow_mul,←pow_mul,show 3*u*2=u*6 by omega]
  rw [square]
  have growth : C < J^6 := strict.trans_le (Nat.le_self_pow (by decide) J)
  have test : C*(2^u)^6 < C*h := calc
    C*(2^u)^6 < J^6*(2^u)^6 := Nat.mul_lt_mul_of_pos_right growth (by positivity)
    _ = (J*2^u)^6 := (mul_pow ..).symm
    _ ≤ _ := floor
  exact Nat.lt_of_mul_lt_mul_left test

theorem family (s : Supply) :
    ∃ (m : Cube.Machines) (q : Process m) (J a N : ℕ), 0<J ∧ 2≤a ∧ ∀ u ≥ N,
      ∃ (l n : ℕ) (B : Port.Board (3*u)) (T : Finset Bits),
        0<u ∧ a≤3*u ∧ B.page.length=J*2^u ∧ Shore.real m.A l ∧
        B.page=Shore.page m.A l ∧ Nonempty (Record q m.A l B) ∧
        Output m q B.page n T ∧ (2^(3*u))^2+1 ≤ (forcedSet B.page).card ∧
        (forcedSet B.page).card<n ∧ B.page.length^6 ≤ 2^a*(forcedSet B.page).card := by
  obtain ⟨m,q,G,K,N,_,_,_,all⟩ := Cube.Weave.joint s
  obtain ⟨_,_,run,_⟩ := m.dec
  obtain ⟨C,H,_,high⟩ := Cube.OriginCut.sixth m.A (Cylinder.alive m.A run)
  let a := C+2
  let J := m.J*2^a
  have twice : 2≤a := Nat.le_add_left _ _
  have strict : C < 2^a :=
    lt_of_le_of_lt (Nat.le_add_right C 2) Nat.lt_two_pow_self
  have big : C<J := strict.trans_le (Nat.le_mul_of_pos_left _ m.pos)
  refine ⟨m,q,J,a,max N (max H a),by omega,twice,fun u hu => ?_⟩
  obtain ⟨x,b,y,n,T,r,stage⟩ := all (u+a) (by omega)
  have size : b.page.length=J*2^u := by
    rw [stage.data.size,Nat.add_comm u a,pow_add,←mul_assoc]
  have rise : u≤(Shore.page m.A x.val).length := by
    rw [←stage.packet,size]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨_,_,_,_,six⟩ := high x ((by omega : H≤u).trans rise)
  have bound : b.page.length^6 ≤ C*(forcedSet b.page).card := by
    rw [stage.packet]
    exact six
  have count : (2^(3*u))^2+1 ≤ (forcedSet b.page).card :=
    enough big (by rw [←size];exact bound)
  have le : 2^(3*u) ≤ (2:ℕ)^(3*(u+a)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  let e : Slot (3*u) ↪ Slot (3*(u+a)) :=
    ⟨Fin.castLE le,fun _ _ eq => Fin.ext (congrArg (@Fin.val (2^(3*(u+a)))) eq)⟩
  obtain ⟨w,_⟩ := SourceScale.keep r e
  have trail : Output m q b.page n T := by rw [stage.packet];exact stage.trail
  exact ⟨x.val,n,SourceScale.restrict b e,T,by omega,by omega,size,x.property,
    stage.packet,⟨w⟩,trail,count,stage.entries.2,bound.trans (Nat.mul_le_mul_right _ strict.le)⟩

end
end FinalWeave.SourceShift
#print axioms FinalWeave.SourceShift.family
