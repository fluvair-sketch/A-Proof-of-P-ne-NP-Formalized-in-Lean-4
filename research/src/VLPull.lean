import KoszulPrice

/-!
Reindexing the third port pulls back actual factors, the replacement
and both error arrays. Arbitrary repetitions do not change the set
of attainable *ordered pairs* of prices, at any precision.
-/
namespace VerifierLift
noncomputable section
variable {I W U : Type} {T : Tensor I W} {r a b q : ℕ}

def pull (e : U → W) (T : Tensor I W) : Tensor I U := fun u => T (e u)

theorem Width.pullback (e : U → W) (h : Width T r) : Width (pull e T) r := by
  obtain ⟨x,y,z,rfl⟩ := h
  refine ⟨x,y,fun i u => z i (e u),?_⟩
  funext u
  rw [pull,Finset.sum_apply,Finset.sum_apply]
  rfl

def Piece.pullback (e : U → W) (p : Piece I W) : Piece I U :=
  ⟨pull e p.val,p.width,p.height,p.factors.pullback e,fun u => p.clear (e u)⟩

def Bill.pullback (e : U → W) (p : Bill T) : Bill (pull e T) where
  count := p.count
  parts := fun i => (p.parts i).pullback e
  G := pull e p.G
  L := pull e p.L
  eq := by
    funext u
    have h := congrFun p.eq (e u)
    simp only [Pi.add_apply,Finset.sum_apply] at h
    simp only [Pi.add_apply,Finset.sum_apply]
    exact h

def Joint.pullback (e : U → W) (p : Joint T) : Joint (pull e T) :=
  ⟨pull e p.F,pull e p.Z,p.first.pullback e,p.second.pullback e⟩

theorem Joint.keeps (e : U → W) (p : Joint T) (h : p.precise q) :
    (p.pullback e).precise q ∧
      (p.pullback e).first.price q = p.first.price q ∧
      (p.pullback e).second.price q = p.second.price q ∧
      (p.pullback e).Z = pull e p.Z ∧ (p.pullback e).F = pull e p.F :=
  ⟨⟨fun u => h.1 (e u),fun u => h.2 (e u)⟩,rfl,rfl,rfl,rfl⟩

def PairCost (T : Tensor I W) (q a b : ℕ) :=
  ∃ p : Joint T, p.precise q ∧ p.first.price q = a ∧ p.second.price q = b

theorem PairCost.pullback (e : U → W) (h : PairCost T q a b) :
    PairCost (pull e T) q a b := by
  obtain ⟨p,acc,l,r⟩ := h
  exact ⟨p.pullback e,(p.keeps e acc).1,l,r⟩

theorem reindex_exact {S : Tensor I U} {e : U → W} {i : W → U}
    (inv : Function.LeftInverse e i) (eq : S = pull e T) :
    (∀ r, Width S r ↔ Width T r) ∧
      (∀ q a b, PairCost S q a b ↔ PairCost T q a b) := by
  have orig : T = pull i S := by
    funext w
    rw [eq,pull,pull,inv w]
  constructor
  · intro r
    exact ⟨fun h => orig.symm ▸ h.pullback i,fun h => eq.symm ▸ h.pullback e⟩
  · intro q a b
    exact ⟨fun h => orig.symm ▸ h.pullback i,fun h => eq.symm ▸ h.pullback e⟩

end
end VerifierLift
