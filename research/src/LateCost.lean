import LateHistory

/-! No assumption that a procedure itself follows prescribed strands.
A single adaptation tree is run on actual possible publications. Each
openAt returns an entire user-selectable block. The output may be a
whole answer table computed once with a shared history. -/
namespace KnotRoundTrip.Next.Late
open Complexity BarrierRoundTrip Finset
open Thread (Built best ports allowed)
open Register (Gate)
open Plain (sound price)
open Stars (W)
open Fan (Block)
open scoped Classical
noncomputable section
variable {n k : ℕ} {g : W → W} {D : Gate}

def agree (D : Gate) (v : Block n) (k : ℕ) := ∃ j : Fin k,
  D (board (blank n k)) (addr k v)=D (board (atOne j v)) (addr k v)

theorem must (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    {v : Block n} (h : agree D v k) :
    addr k v∈Reverse.firstSet D (board (blank n k)) := by
  obtain ⟨j,e⟩ := h
  exact Reverse.first_mem.mpr ⟨e.trans
    (Plain.says_no (b _) ((Thread.missing (b _) _).mpr (locked j v)) _ (s _)),
    (offered (free _ _)).1⟩

theorem many (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (U : Finset (Block n)) (h : ∀ v∈U, agree D v k) :
    let x := board (blank n k)
    U.card≤(Reverse.firstSet D x).card ∧ 2*U.card≤price x (g x) (Reverse.norm D x)+1 ∧
    2*U.card≤price x (g x) (D x)+1 := by
  let x := board (blank n k)
  have c : U.image (addr k)⊆Reverse.firstSet D x := by
    intro a m
    obtain ⟨v,q,rfl⟩ := mem_image.mp m
    exact must b s (h v q)
  have l := card_le_card c
  rw [card_image_of_injective _ (injective k)] at l
  have p := Reverse.original (b x) (s x)
  unfold x at p l
  exact ⟨l,by omega,by omega⟩

theorem exponential (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (h : ∀ v : Block n, agree D v k) :
    let x := board (blank n k)
    (∀ v : Block n, addr k v∈Reverse.firstSet D x) ∧
    2^n≤(Reverse.firstSet D x).card ∧ 2^n-1≤(Reverse.lastSet D x).card ∧
    2^(n+1)≤price x (g x) (Reverse.norm D x)+1 ∧ 2^(n+1)≤price x (g x) (D x)+1 := by
  let x := board (blank n k)
  have q := many b s univ (fun v _ => h v)
  have eq : (univ : Finset (Block n)).card=2^n := by
    simp [Block]
  rw [eq] at q
  have r := (Reverse.original (b x) (s x)).1
  rw [pow_succ']
  exact ⟨fun v => must b s (h v),q.1,by dsimp only at q ⊢;unfold x at r;omega,q.2⟩

theorem table (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (T : Tree n k (Block n → Bool))
    (ok : ∀ p, ∀ v : Block n, output p T v=D (board p) (addr k v))
    {j : Fin k} (unseen : j∉visits (blank n k) T) :
    let x := board (blank n k)
    2^n-1≤(Reverse.lastSet D x).card ∧
    2^(n+1)≤price x (g x) (Reverse.norm D x)+1 ∧ 2^(n+1)≤price x (g x) (D x)+1 := by
  have q (v : Block n) : agree D v k := by
    refine ⟨j,?_⟩
    rw [←ok,←ok,output,output,avoid unseen v]
  exact (exponential b s q).2.2

theorem individual (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (T : Block n → Tree n k Bool)
    (ok : ∀ p, ∀ v : Block n, output p (T v)=D (board p) (addr k v))
    (early : ∀ v, ∃ j, j∉visits (blank n k) (T v)) :
    let x := board (blank n k)
    2^(n+1)≤price x (g x) (D x)+1 := by
  have q (v : Block n) : agree D v k := by
    obtain ⟨j,u⟩ := early v
    refine ⟨j,?_⟩
    rw [←ok,←ok,output,output,avoid u v]
  exact (exponential b s q).2.2.2.2

theorem compulsory (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (T : Block n → Tree n k Bool)
    (ok : ∀ p, ∀ v : Block n, output p (T v)=D (board p) (addr k v))
    (bestCost : price (board (blank n k)) (g (board (blank n k))) (D (board (blank n k)))=1)
    (v : Block n) (notTop : v≠top n) :
    ∀ j, j∈visits (blank n k) (T v) := by
  intro j
  by_contra no
  let x := board (blank n k)
  have e : agree D v k := by
    refine ⟨j,?_⟩
    rw [←ok,←ok,output,output,avoid no v]
  have m := Reverse.first_mem.mp (must b s e)
  have a := (Plain.tight (b x) _).mp ⟨s x,bestCost⟩
  have f := a (addr k v) (allowed.mpr m.2.1)
  have eq : Thread.marked (g x) (addr k v)=true := f.symm.trans m.1
  have win := (Thread.missing (b x) _).mp (of_decide_eq_true eq)
  exact notTop (injective k ((Thread.max_unique _).unique win (all_free _ _)))
end
end KnotRoundTrip.Next.Late
