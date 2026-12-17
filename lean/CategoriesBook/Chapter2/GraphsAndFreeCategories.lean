import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Categories for the Working Mathematician — Chapter II, Lean companion

Graphs and free categories: morphisms of graphs, the free category on a
graph with its universal property, and the free monoid on a set.
Each declaration matches a `lean` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch2

universe u v

open CategoryTheory Opposite

/-! ## 7. Graphs and Free Categories -/

-- Lean definition: morphism of graphs.
/-- A morphism of graphs is a `Prefunctor` between the underlying quivers. -/
abbrev graphMorphism
    (V W : Type u)
    [Quiver.{v} V]
    [Quiver.{v} W] :=
  V ⥤q W

-- Lean proof of Theorem 2.44 (free category on a graph).
/-- The free category on a graph (quiver) `V`: arrows are paths of `V`. -/
abbrev freeCategory
    (V : Type u)
    [Quiver.{v} V] :=
  CategoryTheory.Paths V

-- Lean proof of Theorem 2.44 (free category on a graph).
/-- The inclusion of a graph into its free category. -/
def freeCategoryInclusion
    (V : Type u)
    [Quiver.{v} V] :
    V ⥤q freeCategory V :=
  CategoryTheory.Paths.of V

-- Lean proof of Theorem 2.44 (free category on a graph).
/-- The unique functor from the free category extending a graph morphism. -/
def freeCategoryLift
    {V : Type u}
    [Quiver.{v} V]
    {C : Type u}
    [Category.{v} C]
    (φ : V ⥤q C) :
    freeCategory V ⥤ C :=
  CategoryTheory.Paths.lift φ

-- Lean proof of Theorem 2.44 (free category on a graph).
/-- The universal property of the free category: the lift restricts to the
given graph morphism. -/
theorem freeCategoryLift_spec
    {V : Type u}
    [Quiver.{v} V]
    {C : Type u}
    [Category.{v} C]
    (φ : V ⥤q C) :
    freeCategoryInclusion V ⋙q (freeCategoryLift φ).toPrefunctor = φ :=
  CategoryTheory.Paths.lift_spec φ

-- Lean proof of Theorem 2.44 (free category on a graph).
/-- Uniqueness in the universal property of the free category. -/
theorem freeCategoryLift_unique
    {V : Type u}
    [Quiver.{v} V]
    {C : Type u}
    [Category.{v} C]
    (φ : V ⥤q C)
    (Φ : freeCategory V ⥤ C)
    (hΦ : freeCategoryInclusion V ⋙q Φ.toPrefunctor = φ) :
    Φ = freeCategoryLift φ :=
  CategoryTheory.Paths.lift_unique φ Φ hΦ

-- Lean proof of Corollary 2.46 (free monoid).
/-- The unit of the free monoid on a set `X`. -/
def freeMonoidUnit
    (X : Type u) :
    X → FreeMonoid X :=
  FreeMonoid.of

-- Lean proof of Corollary 2.46 (free monoid).
/-- The monoid homomorphism extending a function from `X` to a monoid `M`. -/
def freeMonoidLift
    {X M : Type u}
    [Monoid M]
    (f : X → M) :
    FreeMonoid X →* M :=
  FreeMonoid.lift f

-- Lean proof of Corollary 2.46 (free monoid).
/-- The lift of a function to the free monoid restricts to the function. -/
theorem freeMonoidLift_spec
    {X M : Type u}
    [Monoid M]
    (f : X → M)
    (x : X) :
    freeMonoidLift f (freeMonoidUnit X x) = f x :=
  rfl

-- Lean proof of Corollary 2.46 (free monoid).
/-- Every monoid homomorphism from a free monoid is determined by its values
on generators. -/
theorem freeMonoidLift_unique
    {X M : Type u}
    [Monoid M]
    (f : X → M)
    (g : FreeMonoid X →* M)
    (h : ∀ x : X, g (freeMonoidUnit X x) = f x) :
    g = freeMonoidLift f := by
  -- Check the image of each word in the free monoid.
  apply MonoidHom.ext
  intro w
  induction w using FreeMonoid.inductionOn with
  | one =>
    -- The empty word maps to the identity.
    exact g.map_one.trans (freeMonoidLift f).map_one.symm
  | of x =>
    -- A generator maps as `h` says.
    exact h x
  | mul a b ha hb =>
    -- A product maps to the product, by the induction hypotheses.
    calc
      g (a * b) = g a * g b := g.map_mul a b
      _ = freeMonoidLift f a * freeMonoidLift f b := by rw [ha, hb]
      _ = freeMonoidLift f (a * b) := ((freeMonoidLift f).map_mul a b).symm

end CategoriesBook.Ch2
