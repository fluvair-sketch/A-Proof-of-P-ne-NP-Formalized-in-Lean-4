import NFormula

/-! The actual unary encodings, including the prescribed 3-CNF split.
These identities keep the shape of the candidate columns independent
of each choice of row and its communication transcript. -/
namespace KnotRoundTrip.Next.Fan
open Complexity Complexity.SAT
open BarrierRoundTrip.Stars (W)
open Guard (pin guarded prepend counter)
open scoped Classical
noncomputable section
variable {n : ℕ} {φ : CNF}

def part (k : ℕ) (φ : CNF) := (CNF.to3Aux k (guarded φ)).1
def rise (a : Lit) := a.mapVar (·+1)
theorem part_nil (k : ℕ) : part k []=[ [pin,Lit.pos 0,Lit.negVar 0] ] := by
  simp only [part,guarded,List.map_nil,List.nil_append,Guard.tail,CNF.to3Aux,
    Clause.to3CNF,List.append_nil]

theorem part_cons (k : ℕ) (a b c : Lit) (t : CNF) :
    part k ([a,b,c]::t)=[pin,rise a,Lit.pos k]::[Lit.negVar k,rise b,rise c]::part (k+1) t := by
  change (CNF.to3Aux k (prepend [a,b,c]::guarded t)).1=_
  rw [CNF.to3Aux]
  simp only [prepend,Clause.mapVar,List.map_cons,List.map_nil,
    Clause.to3CNF,List.cons_append,List.nil_append,rise]
  rfl

theorem triple {c : Clause} (h : c.length=3) : ∃ a b d, c=[a,b,d] := by
  obtain _|⟨a,c⟩ := c
  · simp at h
  obtain _|⟨b,c⟩ := c
  · simp at h
  obtain _|⟨d,c⟩ := c
  · simp at h
  rw [show c=[] by simpa using h]
  exact ⟨_,_,_,rfl⟩

theorem unchanged (h : φ.Is3CNF) (k : ℕ) : (CNF.to3Aux k φ).1=φ := by
  induction φ generalizing k with
  | nil => rfl
  | cons c t ih =>
    obtain ⟨l,v⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨a,b,d,rfl⟩ := triple l
    rw [CNF.to3Aux]
    dsimp only
    rw [ih v]
    simp only [Clause.to3CNF,List.cons_append,List.nil_append]

theorem formula_word (h : φ.Is3CNF) :
    Guard.word φ.encode=(part (counter φ) φ).encode := by
  apply Guard.exact
  rw [ThreeSAT.reduction,CNF.decode?_encode]
  exact congrArg CNF.encode (unchanged h _)

theorem initial (h : φ.Is3CNF) :
    (guarded φ).encode.length=φ.encode.length+10*φ.length+14 := by
  induction φ with
  | nil => rfl
  | cons c t ih =>
    obtain ⟨l,v⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨a,b,d,rfl⟩ := triple l
    change (CNF.encode (prepend [a,b,d]::guarded t)).length=_
    have eq := ih v
    rw [CNF.encode_cons,List.length_append,eq,CNF.encode_cons,List.length_append]
    simp only [List.length_append,Clause.length_encode,prepend,pin,Lit.negVar,
      Clause.mapVar,List.map_cons,List.map_nil,Lit.mapVar,List.foldr_cons,List.foldr_nil,
      List.length_cons,List.length_nil,Lit.encodeRaw_length]
    omega

theorem split_size (h : φ.Is3CNF) (k : ℕ) :
    (part k φ).encode.length=φ.encode.length+14+φ.length*(18+4*k)+2*φ.length^2 := by
  induction φ generalizing k with
  | nil => rw [part_nil,List.length_nil,Nat.zero_mul];rfl
  | cons c t ih =>
    obtain ⟨l,v⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨a,b,d,rfl⟩ := triple l
    rw [part_cons]
    simp only [CNF.encode_cons,List.length_append,ih v]
    simp only [Clause.length_encode,pin,Lit.negVar,Lit.pos,
      rise,Lit.mapVar,List.foldr_cons,List.foldr_nil,List.length_cons,List.length_nil,
      Lit.encodeRaw_length]
    ring

def beginAt (n : ℕ) := 10*n^2+76*n+39
def longSize (n : ℕ) := 120*n^3+980*n^2+884*n+204

theorem first (r : Rule n) : counter (formula r)=beginAt n := by
  rw [counter,initial (syntax_ok _),number,show (formula r).encode.length=rawSize n from size r,
    beginAt,rawSize]
  ring

theorem fixed (r : Rule n) : panel r=(part (beginAt n) (formula r)).encode := by
  rw [panel,source,formula_word (syntax_ok _),first]

theorem long (r : Rule n) : (panel r).length=longSize n := by
  rw [fixed,split_size (syntax_ok _),number,show (formula r).encode.length=rawSize n from size r,
    longSize,rawSize,beginAt]
  ring

theorem too_large (n : ℕ) : n+1<beginAt n ∧ beginAt n+(3*n+1)≤longSize n := by
  unfold beginAt longSize
  omega

theorem after {u v : CNF} (h : (u++v : CNF).Is3CNF) (k : ℕ) :
    ∃ pre, (part k (u++v)).encode=pre++(part (k+u.length) v).encode := by
  induction u generalizing k with
  | nil => exact ⟨[],rfl⟩
  | cons c t ih =>
    obtain ⟨l,y⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨a,b,d,rfl⟩ := triple l
    obtain ⟨pre,e⟩ := ih y (k+1)
    rw [List.cons_append,part_cons,CNF.encode_cons,CNF.encode_cons,e,
      List.length_cons,show k+1+t.length=k+(t.length+1) by omega]
    simp only [← List.append_assoc]
    exact ⟨_,rfl⟩

def common (n : ℕ) := (part (beginAt n+2*n) (repeatEnd n)).encode
theorem common_tail (r : Rule n) :
    (∃ u, panel r=u++common n) ∧ 40*n^3≤(common n).length := by
  have e := after (u:=batch r) (v:=repeatEnd n) (syntax_ok r) (beginAt n)
  rw [length_batch] at e
  refine ⟨by rw [fixed,formula];exact e,?_⟩
  have ok : (repeatEnd n).Is3CNF := by
    intro c m
    rw [(List.mem_replicate.mp m).2]
    rfl
  rw [common,split_size ok,repeatEnd,end_size,List.length_replicate,beginAt]
  ring_nf
  omega

end
end KnotRoundTrip.Next.Fan
