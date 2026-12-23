import OwnCone

/-! A window of H+1 possible root times costs one cone of depth 2H.
The containing cone is only a counting device: each actual dependency
uses the original root and its own layer in the original cone. -/
namespace CoastlineQ.Own.Cone
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A)

theorem shift {s H u D : ℕ} (right : s≤u) (enough : u+H≤s+D) :
    pool A x s H ⊆ pool A x u D := by
  intro z h
  rw [fields_iff] at h ⊢
  obtain ⟨t,m,a,v,eq,fit,lo,hi,origin,w,o,slots⟩ := h
  have l : s-t ≤ u-t := by omega
  exact ⟨t,m,a,v,eq,fit,by omega,by omega,origin,near_mono w l,near_mono o l,
    fun i => near_mono (slots i) l⟩

def window (τ H k : ℕ) (z : Bits) := ∃ s ∈ Finset.Icc τ (τ+H), region A x s H k z
def band (τ H : ℕ) := (Finset.Icc τ (τ+H)).biUnion fun s => pool A x s H

variable (τ H : ℕ)

theorem window_root (ready : Time.ready j A≤length A x) {s : ℕ}
    (time : s<(packet A x).d) (lo : τ≤s) (hi : s≤τ+H) :
    window A x τ H H (Time.word A (length A x) s) :=
  ⟨s,Finset.mem_Icc.mpr ⟨lo,hi⟩,root A x s H ready time⟩

theorem window_follows (C : RawCircuit) (fixed : pinned A x C) :
    Backward.follows (packet A x) (Backward.allowed C) (window A x τ H) := by
  rintro k r t m a v ok dec live prev ⟨s,mem,nearby⟩ f dist
  exact ⟨s,mem,follows A x s H C fixed k r t m a v ok dec live prev nearby f dist⟩

theorem mem_band {z : Bits} : z ∈ band A x τ H ↔ ∃ k, window A x τ H k z := by
  rw [band,Finset.mem_biUnion]
  constructor
  · rintro ⟨s,m,h⟩
    rw [mem_pool] at h
    obtain ⟨k,g⟩ := h
    exact ⟨k,s,m,g⟩
  · rintro ⟨k,s,m,h⟩
    exact ⟨s,m,subset A x s H k z h⟩

theorem band_subset : band A x τ H ⊆ pool A x (τ+H) (2*H) := by
  intro z h
  rw [band,Finset.mem_biUnion] at h
  obtain ⟨s,m,hit⟩ := h
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp m
  exact shift A x hi (by omega) hit

theorem band_price : (band A x τ H).card ≤ 32*factor A*(H+1)^5 := by
  apply (Finset.card_le_card (band_subset A x τ H)).trans
  apply (price A x (τ+H) (2*H)).trans
  apply (Nat.mul_le_mul_left (factor A) (Nat.pow_le_pow_left
    (by omega : 2*H+1≤2*(H+1)) 5)).trans
  exact le_of_eq (by ring)

def windows (W : Finset ℕ) (H k : ℕ) (z : Bits) := ∃ τ∈W, window A x τ H k z
def bands (W : Finset ℕ) (H : ℕ) := W.biUnion fun τ => band A x τ H

theorem windows_follows (W : Finset ℕ) (C : RawCircuit) (fixed : pinned A x C) :
    Backward.follows (packet A x) (Backward.allowed C) (windows A x W H) := by
  rintro k r t m a v ok dec live prev ⟨s,mem,nearby⟩ f dist
  exact ⟨s,mem,window_follows A x s H C fixed k r t m a v ok dec live prev nearby f dist⟩

theorem mem_bands (W : Finset ℕ) {z : Bits} :
    z ∈ bands A x W H ↔ ∃ k, windows A x W H k z := by
  rw [bands,Finset.mem_biUnion]
  constructor
  · rintro ⟨s,m,h⟩
    rw [mem_band] at h
    obtain ⟨k,g⟩ := h
    exact ⟨k,s,m,g⟩
  · rintro ⟨k,s,m,h⟩
    exact ⟨s,m,(mem_band A x s H (z:=z)).mpr ⟨k,h⟩⟩

theorem bands_price (W : Finset ℕ) :
    (bands A x W H).card ≤ W.card * (32*factor A*(H+1)^5) := by
  unfold bands
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ W, 32*factor A*(H+1)^5 := Finset.sum_le_sum fun s _ => band_price A x s H
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

end
end CoastlineQ.Own.Cone
#print axioms CoastlineQ.Own.Cone.band_subset
#print axioms CoastlineQ.Own.Cone.window_follows
#print axioms CoastlineQ.Own.Cone.windows_follows
#print axioms CoastlineQ.Own.Cone.bands_price
