import LWord

/-! Closed-form diagram. Each row of the recursive construction
doubles its basic alternating length. Its proof uses only the Artin
relation and ordinary group algebra. -/
namespace KnotRoundTrip.Next.JointLink
namespace Artin
variable {G : Type} [Group G] {a b : G}

def tie (x y : G) := x*y*x⁻¹*y⁻¹
def lock (x y : G) : ℕ → G
  | 0 => y
  | r+1 => tie x (lock x y r)
def loop (x y : G) (m r : ℕ) := tie (x^m) (lock x y r)

def body : ℕ → List Bool
  | 0 => []
  | r+1 => body r ++ [true,false,true] ++ mirror (body r)
def picture (k r : ℕ) : List Bool :=
  List.replicate k true ++ [false] ++ body r ++ [true] ++
    List.replicate k false ++ [true] ++ mirror (body r) ++ [false]

theorem body_len (r : ℕ) : (body r).length+3=3*2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [body,mirror,List.length_append,List.length_map,List.length_reverse,
      List.length_cons,List.length_nil,pow_succ]
    omega

theorem crossing (m r : ℕ) : (picture (2*m+1) r).length=4*m+6*2^r := by
  simp only [picture,mirror,List.length_append,List.length_map,List.length_reverse,
    List.length_cons,List.length_nil,List.length_replicate]
  have h := body_len r
  omega

theorem display (a b : G) (k r : ℕ) :
    run a b (picture k r) =
    a^k*b⁻¹*run a b (body r)*a*(b^k)⁻¹*a*run a b (mirror (body r))*b⁻¹ := by
  simp only [picture,joined,pos,neg,show run a b [false]=b⁻¹ by simp [run],
    show run a b [true]=a by simp [run]]

theorem core (a b : G) (r : ℕ) :
    run a b (picture 1 r)=a*b⁻¹*run a b (body (r+1))*b⁻¹ := by
  rw [display,body,joined,joined,show run a b [true,false,true]=a*b⁻¹*a by simp [run,mul_assoc]]
  group

theorem first (h : relation a b) (k : ℕ) :
    tie (a^(k+1)) (b^2)=run a b (picture k 0) := by
  have t := (slide h 2).symm
  rw [display,body,show mirror []=[] from rfl,show run a b []=1 by rfl]
  unfold tie
  calc
    _ = a^k*(a*b^2*a⁻¹)*(a^k)⁻¹*(b^2)⁻¹ := by group
    _ = a^k*b⁻¹*a*((a*b)*(a^k)⁻¹)*(b^2)⁻¹ := by rw [t,pow_two a];group
    _ = _ := by rw [through h k];group

theorem next (h : relation a b) (k : ℕ) (w : List Bool) :
    tie (a^(k+1)) (a*b⁻¹*run a b w*b⁻¹) =
      a^2*(a^k*b⁻¹*run a b w*a*(b^k)⁻¹*a*run a b (mirror w)*b⁻¹)*(a^2)⁻¹ := by
  let D := delta a b
  unfold tie
  calc
    _ = a^(k+1)*a*b⁻¹*run a b w*(b⁻¹*(a^(k+1))⁻¹*b)*
      (run a b w)⁻¹*b*a⁻¹ := by group
    _ = a^(k+1)*a*b⁻¹*run a b w*(b⁻¹*(a^(k+1))⁻¹*b*D)*
      run a b (mirror w)*(D⁻¹*b*a⁻¹) := by rw [swap h];unfold D;group
    _ = _ := by unfold D;rw [connector h,exit h];group

theorem wrap (x y : G) (m r : ℕ) :
    tie (x^m) (x^r*y*(x^r)⁻¹)=x^r*tie (x^m) y*(x^r)⁻¹ := by
  unfold tie;group

/-- For a positive number of extra refusals, the word is conjugate to
the displayed representative by X^r. The conjugator is independent of m. -/
theorem normal (h : relation a b) (r m : ℕ) :
    loop (a^2) (b^2) (m+1) r =
      (a^2)^r*run a b (picture (2*m+1) r)*((a^2)^r)⁻¹ := by
  have p : (a^2)^(m+1)=a^(2*m+1+1) := by rw [←pow_mul];congr 1
  induction r generalizing m with
  | zero => rw [loop,lock,p,first h,pow_zero,one_mul,inv_one,mul_one]
  | succ r ih =>
    have e : lock (a^2) (b^2) (r+1) =
        (a^2)^r*run a b (picture 1 r)*((a^2)^r)⁻¹ := by
      have z := ih 0 (by simp)
      simpa only [loop,zero_add,mul_zero,pow_one,lock] using z
    rw [loop,e,wrap,core,p,next h,display]
    group

end Artin
end KnotRoundTrip.Next.JointLink
