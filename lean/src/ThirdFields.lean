import ThirdLate
import CoastEncode

/-! Read both address tags and both value words directly from the
existing keepTypedQuery. No new fields are added to the checker. -/
namespace CoastlineQ.NativeJoin
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
def isOut : Writable → Bool | .work _ => false | .out _ => true
def upper (s : Γ) := (initialValueBits s)[0]?.getD false
def lower (s : Γ) := (initialValueBits s)[1]?.getD false

theorem decode (a : Writable) (s : Γ) :
    (!isOut a || (upper s || !lower s))=clean a s := by
  cases a <;> cases s <;> rfl

def fields (w : ℕ) (x : Bits) (a : Loc) (v : Ink) :=
  x[5*w]?=some (isOut (a 0)) ∧ x[6*w+1]?=some (isOut (a 1)) ∧
  x[7*w+2]?=some (upper (v 0)) ∧ x[7*w+3]?=some (lower (v 0)) ∧
  x[7*w+4]?=some (upper (v 1)) ∧ x[7*w+5]?=some (lower (v 1))

theorem index_right (a b : Bits) (i j : ℕ) (h : i=a.length+j) :
    (a++b)[i]?=b[j]? := by
  rw [h,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem get (D : TMDesc) (w t : ℕ) (m : Meta D.toTM.Q) (a : Loc) (v : Ink) :
    fields w (query D w t m a v) a v := by
  let h := typedInvHeader D w t m
  let u := keepAddressBits w (a 0)
  let z := keepAddressBits w (a 1)
  let l := initialValueBits (v 0)
  let r := initialValueBits (v 1)
  have e : query D w t m a v=h++(u++(z++(l++r))) := by
    simp only [format,h,u,z,l,r,List.append_assoc]
  have hq : h.length=5*w := head_size _
  have h₀ : u.length=w+1 := address_size _
  have h₁ : z.length=w+1 := address_size _
  have p : l.length=2 := val_size _
  have tag (b : Writable) : (keepAddressBits w b)[0]?=some (isOut b) := by cases b <;> rfl
  have hi (s : Γ) : (initialValueBits s)[0]?=some (upper s) := by cases s <;> rfl
  have lo (s : Γ) : (initialValueBits s)[1]?=some (lower s) := by cases s <;> rfl
  rw [fields,e]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [index_right _ _ _ 0 (by omega),List.getElem?_append_left (by omega)]
    exact tag _
  · rw [index_right _ _ _ (w+1) (by omega),index_right _ _ _ 0 (by omega),
        List.getElem?_append_left (by omega)]
    exact tag _
  · rw [index_right _ _ _ (2*w+2) (by omega),index_right _ _ _ (w+1) (by omega),
        index_right _ _ _ 0 (by omega),List.getElem?_append_left (by omega)]
    exact hi _
  · rw [index_right _ _ _ (2*w+3) (by omega),index_right _ _ _ (w+2) (by omega),
        index_right _ _ _ 1 (by omega),List.getElem?_append_left (by omega)]
    exact lo _
  · rw [index_right _ _ _ (2*w+4) (by omega),index_right _ _ _ (w+3) (by omega),
        index_right _ _ _ 2 (by omega),index_right _ _ _ 0 (by omega)]
    exact hi _
  · rw [index_right _ _ _ (2*w+5) (by omega),index_right _ _ _ (w+4) (by omega),
        index_right _ _ _ 3 (by omega),index_right _ _ _ 1 (by omega)]
    exact lo _

end
end CoastlineQ.NativeJoin
#print axioms CoastlineQ.NativeJoin.get
