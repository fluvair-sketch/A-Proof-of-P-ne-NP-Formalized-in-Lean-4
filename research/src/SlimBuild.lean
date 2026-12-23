import SlimGuard

/-! Count one complete circuit for all rows. This is an upper
bound for an actual rejecting trajectory, not a verification
oracle. The short field width is a proof parameter only. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}

variable {P : Packet} {f : Cfg 1 P.D.toTM.Q} {B : ℕ}

theorem short (h : Negative P.D P.w P.d P.cfg) (b : P.D.w<u)
    (start : metaAtMost B (viewMeta P.cfg)) (space : B+H<2^u)
    (l : u+1≤P.w) (v : H≤P.d) :
    ∃ (ctrl : ℕ → Meta P.D.toTM.Q) (ink : ℕ → Writable → Γ) (U : Finset Writable),
      Segment P H U ctrl ink ∧
      Tests P.D P.w (count P.w u H) (exactTest P.D H U ctrl ink) := by
  let R : Packet := ⟨P.D,u,H,P.cfg,P.state⟩
  have t : Negative R.D R.w R.d R.cfg := ⟨b,⟨B,start,space⟩,h.trace⟩
  obtain ⟨ctrl,ink,U,E,s,a,s₁,s₂,out,heads,step,endAt⟩ := Early.trace R t H le_rfl
  obtain ⟨_,_,wide⟩ := h.space
  exact ⟨ctrl,ink,U,⟨grow s (by change u≤P.w;omega),by omega,s₁,s₂,out,heads,step,endAt⟩,
    guarded l b s a⟩

theorem upper (h : Negative P.D P.w P.d P.cfg) (b : P.D.w<u)
    (start : metaAtMost B (viewMeta P.cfg)) (space : B+H<2^u)
    (l : u+1≤P.w) (go : P.D.toTM.reachesIn H P.cfg f)
    (halt : P.D.toTM.halted f) (v : H≤P.d) :
    ∃ C, Clip.solves P C ∧ C.length≤count P.w u H ∧
      C.encode.length≤Coast.Table.price (Coast.Native.width P.w) (count P.w u H) := by
  obtain ⟨ctrl,ink,U,r,G,shape,size,ok⟩ := short h b start space l v
  let W := Coast.Native.width P.w
  let C := G.compileRaw W
  obtain ⟨wf,j,z⟩ := Raw.render _ G (by unfold W Coast.Native.width;omega : 0<W) shape
  have g : C.length≤count P.w u H := j.trans_le size
  have c : C.encode.length≤Coast.Table.price W C.length := RawCircuit.encode_length_le _ _ _ rfl wf.2
  refine ⟨C,⟨wf,fun y => ?_⟩,g,c.trans (Coast.Table.mono g)⟩
  have e : Clip.Closed P H U ctrl ink (invariantOfCode (k:=2) P.D P.w C) := by
    intro t m a v fit
    let x := query P.D P.w t m a v
    have length : x.length=W := fixed m a v
    change Binary.observe C x=true ↔ _
    rw [z x length];exact ok _ _ _ _ fit
  exact Clip.accepted r (Clip.halted r go halt) e y

def unitWidth (D : TMDesc) (B H : ℕ) := max (D.w+1) (B+H).size
theorem select_width (D : TMDesc) (B H : ℕ) :
    D.w<unitWidth D B H ∧ B+H<2^unitWidth D B H := by
  refine ⟨Nat.lt_succ_of_le (Nat.le_refl _) |>.trans_le (le_max_left _ _),?_⟩
  exact Nat.size_le.mp (le_max_right _ _)

end
end KnotRoundTrip.Next.Shore.Slim
