import QuantSpell

/-! Every permitted old time and all three independently chosen head
coordinates can be spelled. Even a value equal to 2^w-1 is allowed.
The successor is not silently assumed to fit the old field. -/
namespace CoastlineQ.Quant.Stop
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
variable {P : Packet}

theorem number (left right : Bits) (o n b : ℕ) {z : Bits}
    (len : left.length=o) (eq : z=left++(Nat.toBits n b++right)) (fit : b<2^n) :
    readNatField z o n=b := by
  rw [readNatField,eq,←len,List.drop_left,List.take_left' (Nat.length_toBits n b)]
  exact Nat.fromBits_toBits fit

theorem header (codec : Codec P) {t : ℕ} {m : Meta P.D.toTM.Q}
    (time : t<2^P.w) (bounds : metaAtMost (2^P.w-1) m) :
    ∃ r a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) := by
  let w := P.w
  let tag := Nat.toBits 2 1
  let dt := Nat.toBits w t
  let q := Nat.toBits w m.state.val
  let ih := Nat.toBits w m.inputHead
  let wh := Nat.toBits w m.workHead
  let oh := Nat.toBits w m.outHead
  let tail := List.replicate (2*(w+1)+8) false
  let z := tag++(dt++(q++(ih++(wh++(oh++tail)))))
  have size : z.length=trialBitLength 2 P.w := by
    simp only [z,tag,dt,q,ih,wh,oh,tail,List.length_append,List.length_replicate,
      Nat.length_toBits,w,trialBitLength]
    omega
  have nz : 0<2^w := Nat.two_pow_pos _
  change metaAtMost (2^w-1) m at bounds
  obtain ⟨i,j,k⟩ := bounds
  have idx : m.state.val<2^w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ m.state.isLt)
      (Nat.pow_lt_pow_right (by decide) codec.fit)
  have tg : readNatField z 0 2=1 :=
    number [] (dt++(q++(ih++(wh++(oh++tail))))) 0 2 1 rfl rfl (by decide)
  have stamp : readNatField z 2 w=t :=
    number tag (q++(ih++(wh++(oh++tail)))) _ _ _ rfl rfl time
  have name : readNatField z (2+w) w=m.state.val :=
    number (tag++dt) (ih++(wh++(oh++tail))) _ _ _
      (by simp [tag,dt,Nat.length_toBits]) (by simp only [z,q,List.append_assoc]) idx
  have input : readNatField z (2+2*w) w=m.inputHead :=
    number (tag++dt++q) (wh++(oh++tail)) _ _ _
      (by simp [tag,dt,q,Nat.length_toBits];omega) (by simp only [z,ih,List.append_assoc]) (by omega)
  have work : readNatField z (2+3*w) w=m.workHead :=
    number (tag++dt++q++ih) (oh++tail) _ _ _
      (by simp [tag,dt,q,ih,Nat.length_toBits];omega) (by simp only [z,wh,List.append_assoc]) (by omega)
  have out : readNatField z (2+4*w) w=m.outHead :=
    number (tag++dt++q++ih++wh) tail _ _ _
      (by simp [tag,dt,q,ih,wh,Nat.length_toBits];omega) (by simp only [z,oh,List.append_assoc]) (by omega)
  refine ⟨z,initialAddr w z,closureOldAddressed w z,?_⟩
  unfold decodeTrialBits
  rw [ite_eq_right (not_ne_iff.mpr size)]
  dsimp only
  rw [tg]
  simp only [show P.w=w from rfl,name,codec.round,stamp,input,work,out,Bind.bind,Option.bind]
  cases m;rfl

theorem spell (codec : Codec P) {t : ℕ} {m : Meta P.D.toTM.Q}
    {a : Addr} (v : Fin 2 ⊕ Bool → Γ) (h : NativeFits P.w t m a) :
    ∃ r∈rows P, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) := by
  obtain ⟨l,i,j,k,all⟩ := h
  obtain ⟨r,b,u,p⟩ := header codec l (m:=m) ⟨by omega,by omega,by omega⟩
  exact recode p a v all

end
end CoastlineQ.Quant.Stop
#print axioms CoastlineQ.Quant.Stop.spell
