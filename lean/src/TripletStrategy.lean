import TripletTransfer

/-! A single FP-issued time, used unchanged for both orders,
already has the full decision strength. Even the weaker task of
making the selector work on the yes middle family suffices. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

def answer (z x : Bits) :=
  x.length=Pick.arity (count z) ∧
    ∀ b, rawTest (Pick.page (count z)) (tape z) (Paired.row (count z) b x)≠[true]
def policy (R : Bits → Bits) := ∀ z, bad z → answer z (R z)
def promised (R : Bits → Bits) :=
  ∀ x, let z := Tandem.middle x
    x∈SAT.language → answer z (R z)
variable {R : Bits → Bits}

theorem pair_eq (z : Bits) : query z=pair (Pick.page (count z)) (tape z) := by
  rw [common_size];rfl
theorem canonical (q : pair (query z) x∉body) :
    answer z (Paired.readTime (count z) x) := by
  rw [pair_eq] at q
  have a : Pick.page (count z)∈dom := valid_packet _
  obtain ⟨_,f⟩ := contract
  have l : x.length=Shore.width (Pick.page (count z)) :=
    Classical.byContradiction fun e => q (f.off _ _ _ a e)
  exact Paired.normalize (typed z true) (typed z false) l
    (fun p => q ((applies _ _ _).mpr ⟨a,p⟩))

theorem decisive (h : answer z x) (b : Bool) :
    pair (query z) (Paired.row (count z) b x)∉body := by
  rw [pair_eq]
  exact fun k => h.2 b ((applies _ _ _).mp k).2

theorem when_invalid (z r : Bits) (k : pair (query z) r∉body) : bad z := by
  obtain ⟨_,d⟩ := contract
  exact fun a => k (Pick.missed d (Blend.scale (emit true z) (emit false z))
    (Blend.showBits (emit true z) (emit false z) true true) a r)
def request (R : Bits → Bits) (z : Bits) :=
  pair (query z) (Paired.row (count z) false (R z))
theorem test (p : promised R) (x : Bits) :
    x∈SAT.language ↔ request R (Tandem.middle x)∉body :=
  ⟨fun k => decisive (p x k) false,fun k => (problem x).mp (when_invalid _ _ k)⟩
theorem cheap (g : R∈FP) : request R∈FP :=
  mem_FP_pair query_fp (Paired.row_fp (A:=count) width_fp g false)

theorem forced (g : R∈FP) (p : promised R) : Complexity.P=NP := by
  obtain ⟨_,d⟩ := contract
  have r : SAT.language ≤ₚ bodyᶜ :=
    ⟨_,mem_FP_comp Tandem.start_fp (cheap g),fun x => test p x⟩
  exact SAT.NPHard_language.P_eq_NP_of_mem_P (r.mem_P (P_compl d.cheap))

theorem all (e : Complexity.P=NP) : ∃ R∈FP, policy R := by
  obtain ⟨R,h,p⟩ := criterion.mpr e
  exact ⟨_,Paired.read_fp (A:=count) width_fp h,fun z k => canonical (p z k)⟩

theorem both : (∃ R∈FP, promised R) ↔ Complexity.P=NP := by
  refine ⟨fun ⟨_,p,q⟩ => forced p q,fun e => ?_⟩
  obtain ⟨R,p,h⟩ := all e
  exact ⟨R,p,fun x k => h _ ((problem x).mpr k)⟩

theorem issued (e : Complexity.P=NP) :
    ∃ R∈FP, policy R ∧
      (∀ b, (fun z => Paired.row (count z) b (R z))∈FP) ∧
      ∀ z, bad z → Function.Injective (fun b => Paired.row (count z) b (R z)) := by
  obtain ⟨R,p,h⟩ := all e
  exact ⟨R,p,h,fun b => Paired.row_fp (A:=count) width_fp p b,
    fun _ k => Paired.separate (h _ k).1⟩

end
end KnotRoundTrip.Next.Shore.Triplet
