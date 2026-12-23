import SameWidth
import BalancedBlock

/-! # Fixed footprints with no old length field

The code records a fixed number of choices per formula. Every codeword
has the same endpoints and the same one- and two-letter counts under
arbitrary common framing. There is no quantification over clock moduli.
-/
namespace EqualCode
open EqualReturn LivePairs LiveFork PNP FixedTests
open PNP.PrefixLanguage (Word)
open BalancedBlock (pack)

theorem framed {x y : Word} (h : x.length=y.length) (l r : Word) :
    stats (l ++ pack x ++ r) = stats (l ++ pack y ++ r) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [stats,BalancedBlock.length,h]
  · simp [stats,List.count_append,BalancedBlock.weight,h]
  · funext a b; exact BalancedBlock.equal_pairs _ _ _ _ h a b

theorem board {x y : Word} (h : x.length=y.length) (f l : Word) :
    Physical (f,l++pack x) (f,l++pack y) := by
  have parent := framed h l []
  rw [List.append_nil,List.append_nil] at parent
  exact Prod.ext rfl (Prod.ext parent (funext (fun b => framed h l [b])))

theorem packed_frame {x y : Word} (h : x.length=y.length) (f l r : Word) :
    stats (packed (f,l++pack x++r)) = stats (packed (f,l++pack y++r)) := by
  simpa only [packed,Complexity.pair,List.append_assoc] using framed h (Complexity.delimit f ++ l) r

/-- A two-block front end. Either component can be fixed to ANY vector
and the other chosen so that the joint data decode to the request.
Neither projection, even including its full length, determines the request. -/
abbrev Vector (n : ℕ) := Fin n → Bool

def decode {n} (a b : Vector n) : Vector n := fun i => a i ^^ b i

theorem free_left {n} (d a : Vector n) : ∃! b, decode a b = d := by
  refine ⟨decode a d,?_,?_⟩
  · funext i;simp [decode]
  · intro b e
    funext i
    exact (by decide : ∀ x y z : Bool, (x ^^ y) = z → y=(x ^^ z)) _ _ _ (congrFun e i)

theorem free_right {n} (d b : Vector n) : ∃! a, decode a b = d := by
  refine ⟨decode d b,?_,?_⟩
  · funext i;simp [decode]
  · intro a e
    funext i
    exact (by decide : ∀ x y z : Bool, (x ^^ y) = z → x=(z ^^ y)) _ _ _ (congrFun e i)

def duplex {n} (a b : Vector n) := List.ofFn a ++ List.ofFn b

theorem shared {n} (a b c d : Vector n) (F front : Word) :
    Physical (F,front ++ pack (duplex a b)) (F,front ++ pack (duplex c d)) :=
  board (by simp [duplex]) _ _

/-- An elementary public construction of a screen from a fixed-shape
data family. The semantic and FP contracts are explicit premises. -/
structure Compiler where
  shape : Word → Word
  data : Query → Word
  fixed : ∀ p q : Query, ∀ a b, Forced p a → Forced q b → p.1=q.1 → (data p).length=(data q).length
  uniform : ∃ f ∈ Complexity.FP, ∀ p, packed (shape p.1, pack (data p)) = f (packed p)
  fresh : ∀ p a, Forced p a → ¬ Complexity.SAT.ThreeSAT.Witness (shape p.1) (pack (data p))
  children : ∀ p a, Forced p a → ∀ b, yes (child (shape p.1, pack (data p)) b) ↔ yes (child p b)

def screen (c : Compiler) : Screen where
  stage p := (c.shape p.1,pack (c.data p))
  uniform := c.uniform
  carries p a f := ⟨c.fresh p a f,fun b => (c.children p a f b).trans (f.2 b)⟩
  fixed p q a b l r eq := by
    rw [eq]
    exact board (c.fixed p q a b l r eq) _ []
end EqualCode
