import Mathlib.Algebra.Free
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monad.Coequalizer
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.TopCat.Adjunctions

/-!
# Categories for the Working Mathematician — Chapter VI, Lean companion

The word monad on types and its algebras (Section 4).

Each public declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The chapter is Mac Lane, *Categories for the Working Mathematician*,
Chapter VI, "Monads and Algebras".
-/

namespace CategoriesBook.Ch6

universe u v

open CategoryTheory Limits

/-! ## 4. Words and free semigroups -/

-- Lean proof of Proposition 6.20 (the word monad).
/-- The word monad `W` on `Type`: `W X` is the free semigroup on `X`, whose elements are
nonempty words.  It is Mathlib's `FreeSemigroup` monad. -/
abbrev wordMonad : Monad (Type u) :=
  -- Mathlib constructs the monad of the free semigroup on a type.
  CategoryTheory.ofTypeMonad FreeSemigroup.{u}

-- Lean definition: the derived binary operation (Definition 6.23).
/-- The binary operation on a `W`-algebra given by the word of length two. -/
def wordAlgebraOp
    {A : wordMonad.Algebra} (x y : A.A) :
    A.A :=
  -- Apply the structure map of `A` to the word `[x, y]`.
  (ConcreteCategory.hom A.a) (FreeSemigroup.of x * FreeSemigroup.of y)

-- Lean proof of Corollary 6.22 (the unit law for W-algebras).
/-- The unit law says the derived unary operation of a `W`-algebra is the identity. -/
theorem wordAlgebra_unit_point
    {A : wordMonad.Algebra} (z : A.A) :
    (ConcreteCategory.hom A.a) (FreeSemigroup.of z) = z := by
  -- Start from the unit law of the algebra.
  have h := ConcreteCategory.congr_hom A.unit z
  -- Rewrite the unit morphism as the free semigroup singleton.
  change (ConcreteCategory.hom A.a)
      ((ConcreteCategory.hom (wordMonad.η.app A.A)) z) = z at h
  change (ConcreteCategory.hom A.a) (FreeSemigroup.of z) = z at h
  exact h

/-- The associativity law of `A` tested on a word of words. -/
private lemma wordAlgebra_assoc_point
    {A : wordMonad.Algebra}
    (w : FreeSemigroup (FreeSemigroup A.A)) :
    (ConcreteCategory.hom A.a) (joinM (m := FreeSemigroup) w) =
      (ConcreteCategory.hom A.a)
        (FreeSemigroup.map
          (fun u : FreeSemigroup A.A => (ConcreteCategory.hom A.a) u) w) := by
  -- Start from the associativity law of the algebra.
  have h := ConcreteCategory.congr_hom A.assoc w
  -- Rewrite the multiplication and the action of the monad functor.
  change (ConcreteCategory.hom A.a)
      ((ConcreteCategory.hom (wordMonad.μ.app A.A)) w) =
    (ConcreteCategory.hom A.a)
      ((ConcreteCategory.hom (wordMonad.map A.a)) w) at h
  change (ConcreteCategory.hom A.a) (joinM (m := FreeSemigroup) w) =
    (ConcreteCategory.hom A.a)
      ((ConcreteCategory.hom (wordMonad.map A.a)) w) at h
  change (ConcreteCategory.hom A.a) (joinM (m := FreeSemigroup) w) =
    (ConcreteCategory.hom A.a)
      (FreeSemigroup.map
        (fun u : FreeSemigroup A.A => (ConcreteCategory.hom A.a) u) w) at h
  exact h

/-- A map of free semigroups sends a product to the product of the images. -/
private lemma freeSemigroup_map_mul_apply
    {α β : Type u} (f : α → β)
    (a b : FreeSemigroup α) :
    FreeSemigroup.map f (a * b) =
      FreeSemigroup.map f a * FreeSemigroup.map f b :=
  -- This is already a lemma in Mathlib.
  FreeSemigroup.map_mul' f a b

-- Lean proof of Corollary 6.22 (associativity for W-algebras).
/-- The binary operation of a `W`-algebra is associative. -/
theorem wordAlgebraOp_assoc
    {A : wordMonad.Algebra} (x y z : A.A) :
    wordAlgebraOp (wordAlgebraOp x y) z = wordAlgebraOp x (wordAlgebraOp y z) := by
  -- Unfold the binary operation on both sides of the goal.
  have ha : (ConcreteCategory.hom A.a) (FreeSemigroup.of x * FreeSemigroup.of y) =
      wordAlgebraOp x y := rfl
  have hb : (ConcreteCategory.hom A.a) (FreeSemigroup.of y * FreeSemigroup.of z) =
      wordAlgebraOp y z := rfl
  -- Apply the associativity law to the triple `[x, y, z]`.
  have h1 := wordAlgebra_assoc_point (A := A)
    (FreeSemigroup.of (FreeSemigroup.of x * FreeSemigroup.of y) *
      FreeSemigroup.of (FreeSemigroup.of z))
  have h2 := wordAlgebra_assoc_point (A := A)
    (FreeSemigroup.of (FreeSemigroup.of x) *
      FreeSemigroup.of (FreeSemigroup.of y * FreeSemigroup.of z))
  -- Rewrite the first application using the unit law.
  have h1' :
      (ConcreteCategory.hom A.a)
        ((FreeSemigroup.of x * FreeSemigroup.of y) * FreeSemigroup.of z) =
      (ConcreteCategory.hom A.a)
        (FreeSemigroup.of ((ConcreteCategory.hom A.a)
            (FreeSemigroup.of x * FreeSemigroup.of y)) * FreeSemigroup.of z) := by
    have hl : joinM (m := FreeSemigroup)
        (FreeSemigroup.of (FreeSemigroup.of x * FreeSemigroup.of y) *
          FreeSemigroup.of (FreeSemigroup.of z)) =
        (FreeSemigroup.of x * FreeSemigroup.of y) * FreeSemigroup.of z := rfl
    have hr : FreeSemigroup.map
        (fun w : FreeSemigroup A.A => (ConcreteCategory.hom A.a) w)
        (FreeSemigroup.of (FreeSemigroup.of x * FreeSemigroup.of y) *
          FreeSemigroup.of (FreeSemigroup.of z)) =
        FreeSemigroup.of ((ConcreteCategory.hom A.a)
            (FreeSemigroup.of x * FreeSemigroup.of y)) *
          FreeSemigroup.of ((ConcreteCategory.hom A.a) (FreeSemigroup.of z)) := by
      rw [freeSemigroup_map_mul_apply, FreeSemigroup.map_of, FreeSemigroup.map_of]
    rw [hl, hr, wordAlgebra_unit_point] at h1
    exact h1
  -- Rewrite the second application using the unit law.
  have h2' :
      (ConcreteCategory.hom A.a)
        (FreeSemigroup.of x * (FreeSemigroup.of y * FreeSemigroup.of z)) =
      (ConcreteCategory.hom A.a)
        (FreeSemigroup.of x * FreeSemigroup.of ((ConcreteCategory.hom A.a)
            (FreeSemigroup.of y * FreeSemigroup.of z))) := by
    have hl : joinM (m := FreeSemigroup)
        (FreeSemigroup.of (FreeSemigroup.of x) *
          FreeSemigroup.of (FreeSemigroup.of y * FreeSemigroup.of z)) =
        FreeSemigroup.of x * (FreeSemigroup.of y * FreeSemigroup.of z) := rfl
    have hr : FreeSemigroup.map
        (fun w : FreeSemigroup A.A => (ConcreteCategory.hom A.a) w)
        (FreeSemigroup.of (FreeSemigroup.of x) *
          FreeSemigroup.of (FreeSemigroup.of y * FreeSemigroup.of z)) =
        FreeSemigroup.of ((ConcreteCategory.hom A.a) (FreeSemigroup.of x)) *
          FreeSemigroup.of ((ConcreteCategory.hom A.a)
            (FreeSemigroup.of y * FreeSemigroup.of z)) := by
      rw [freeSemigroup_map_mul_apply, FreeSemigroup.map_of, FreeSemigroup.map_of]
    rw [hl, hr, wordAlgebra_unit_point] at h2
    exact h2
  -- Reduce the goal to associativity of multiplication in `FreeSemigroup`.
  change (ConcreteCategory.hom A.a)
      (FreeSemigroup.of (wordAlgebraOp x y) * FreeSemigroup.of z) =
    (ConcreteCategory.hom A.a)
      (FreeSemigroup.of x * FreeSemigroup.of (wordAlgebraOp y z))
  rw [← ha, ← hb, ← h1', ← h2']
  exact congrArg (ConcreteCategory.hom A.a)
    (mul_assoc (FreeSemigroup.of x) (FreeSemigroup.of y) (FreeSemigroup.of z))

end CategoriesBook.Ch6
