import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Categories for the Working Mathematician — Chapter VII: Coherence

Lean companion for Chapter VII, Section 2. The declarations match the
`\lean{...}` tags of the chapter: binary words and the unitors of the unit
object.
-/

namespace CategoriesBook.Ch7

universe u v

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory

/-! ## 2. Coherence -/

-- Lean definition: binary words.
/-- Binary words of Mac Lane's coherence theorem: length zero word `e₀`,
length one word `(-)`, and the product `v □ w`. -/
inductive BinaryWord : Type
  | e0 : BinaryWord
  | var : BinaryWord
  | mul : BinaryWord → BinaryWord → BinaryWord

/-- The length of a binary word, defined by recursion. -/
def binaryWordLength : BinaryWord → Nat
  | BinaryWord.e0 => 0
  | BinaryWord.var => 1
  | BinaryWord.mul x y => binaryWordLength x + binaryWordLength y

-- Lean proof: the variable binary word has length one.
/-- The variable word has length one. -/
theorem binaryWordLength_var : binaryWordLength BinaryWord.var = 1 :=
  rfl

-- Lean proof: the two unitors of the unit object agree.
/-- A consequence of the coherence theorem: the two unitors of the unit object
agree. (The full free-monoidal-category statement of Theorem 2.1 is not
formalized here; this is a faithful consequence.) -/
theorem unitors_equal {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] :
    (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom :=
  MonoidalCategory.unitors_equal

end CategoriesBook.Ch7
