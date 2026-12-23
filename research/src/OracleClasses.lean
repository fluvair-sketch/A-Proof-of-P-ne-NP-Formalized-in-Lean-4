import OracleFP
import ReserveUniform
import HierarchyList

/-! The deterministic class is the existing OracleTM time class.
Its existential extension allows a witness length between two
polynomials (including equal lengths and the usual zero lower bound)
and an ordinary uniform FP preprocessor of the pair. This is a
verifier definition, not an assertion that Complexitylib already
defines nondeterministic oracle machines. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section

def det (A : BooleanOracle) : Set Language := {L | fast A L}
def nondet (A : BooleanOracle) : Set Language :=
  {L | ∃ V∈det A, ∃ g∈FP, ∃ a b : Polynomial ℕ, ∀ x : W, x∈L ↔
    ∃ v : W, a.eval x.length≤v.length ∧ v.length≤b.eval x.length ∧ g (pair x v)∈V}

theorem standard {V : Language} {A : BooleanOracle} {p : Polynomial ℕ} (h : V∈det A) :
    {x : W | ∃ w : W, w.length≤p.eval x.length ∧ pair x w∈V}∈nondet A := by
  exact ⟨_,h,_,id_mem_FP,0,p,by simp⟩

theorem subset (A : BooleanOracle) : det A⊆nondet A := by
  intro L h
  refine ⟨L,h,pairFst,pairFst_mem_FP,0,0,fun x => ?_⟩
  exact ⟨fun p => ⟨[],by simp,by simp,by rwa [pairFst_pair]⟩,
    fun ⟨_,_,_,q⟩ => by rwa [pairFst_pair] at q⟩

theorem separated {A : BooleanOracle} {L : Language} (h : BarrierRoundTrip.Relative.both A L) :
    L∈nondet A ∧ Lᶜ∈nondet A := by
  obtain ⟨V,ok,c,g⟩ := h
  obtain ⟨e,m⟩ := (PolyBound.id.add (PolyBound.const 12)).bigO
  have o (b) : ok b∈det A := ⟨_,e,V b,_,m,c b⟩
  have p (b) (x : W) : (x∈L ↔ b=true) ↔
      ∃ v : W, Polynomial.X.eval x.length≤v.length ∧ v.length≤Polynomial.X.eval x.length ∧
        pairSnd (pair x v)∈ok b := by
    obtain ⟨k,_,t⟩ := g x
    simp only [Polynomial.eval_X,pairSnd_pair]
    constructor
    · intro r
      have e := (t b k).mpr ⟨r,rfl⟩
      exact ⟨k,e.1.ge,e.1.le,e.2⟩
    rintro ⟨v,a,d,z⟩
    exact ((t _ _).mp ⟨le_antisymm d a,z⟩).1
  exact ⟨⟨_,o true,_,pairSnd_mem_FP,Polynomial.X,Polynomial.X,fun x => by simpa using p true x⟩,
    ⟨_,o false,_,pairSnd_mem_FP,Polynomial.X,Polynomial.X,fun x => by simpa using p false x⟩⟩

theorem minus (U : BooleanOracle) :
    ∃ (A : BooleanOracle) (L : Language), (∀ z, A (false::z)=U z) ∧
      L∈nondet A ∧ Lᶜ∈nondet A ∧ L∉det A ∧ det A≠nondet A := by
  obtain ⟨A,L,p,t,z⟩ := BarrierRoundTrip.Relative.extend_base U
  have k := separated t
  exact ⟨A,L,p,k.1,k.2,z,fun e => z (show L∈det A by rw [e];exact k.1)⟩

def graph (f : ↥FP) : Language := {z | f.val (pairFst z)=pairSnd z}
theorem graph_in (f : ↥FP) : graph f∈P :=
  FPPred.mem_P (Board.eq_fp (mem_FP_comp pairFst_mem_FP f.property) pairSnd_mem_FP)
theorem graph_inj : Function.Injective graph := by
  intro f g h
  apply Subtype.ext
  funext x
  have v : pair x (g.val x)∈graph g := by simp [graph]
  rw [←h] at v
  simpa [graph] using v

theorem indices : ∃ f : ↥FP → ℕ, Function.Injective f := by
  obtain ⟨a,t⟩ := HierarchyList.base
  choose r e using (fun g : ↥FP => t _ (graph_in g))
  exact ⟨r,fun u v h => graph_inj ((e u).symm.trans ((congrArg a h).trans (e v)))⟩

end
end KnotRoundTrip.Next.OracleControl
