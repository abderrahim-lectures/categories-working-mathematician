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

Algebras for a monad, the Eilenberg–Moore adjunction, and the comparison
functor (Sections 2 and 3).

Each public declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The chapter is Mac Lane, *Categories for the Working Mathematician*,
Chapter VI, "Monads and Algebras".
-/

namespace CategoriesBook.Ch6

universe u v

open CategoryTheory Limits

/-! ## 2. Algebras for a monad -/

-- Lean definition: free T-algebra (Definition 6.11).
/-- The free `T`-algebra on an object `X`: underlying object `T X` with
structure map `μ_X`. -/
def freeAlgebra
    {C : Type u} [Category.{v} C]
    (T : Monad C) (X : C) :
    T.Algebra :=
  -- The free algebra functor sends `X` to its image under `Monad.free`.
  (Monad.free T).obj X

-- Lean definition: morphism of T-algebras (Definition 6.10).
/-- A morphism of `T`-algebras commutes with the structure maps. -/
theorem algebraHomCommutes
    {C : Type u} [Category.{v} C] {T : Monad C}
    {A B : T.Algebra} (f : A ⟶ B) :
    T.map f.f ≫ B.a = A.a ≫ f.f :=
  -- The commuting square is the defining field of the algebra morphism.
  f.h

-- Lean proof of Proposition 6.12 (the structure map from the free algebra).
/-- The structure map `h : T x → x` of a `T`-algebra is a morphism from the free algebra
`⟨T x, μ_x⟩` to `⟨x, h⟩`. -/
def algebraStructureHom
    {C : Type u} [Category.{v} C]
    (T : Monad C) (A : T.Algebra) :
    (Monad.free T).obj A.A ⟶ A where
  -- The underlying morphism is the structure map of `A`.
  f := A.a
  -- The algebra law says this map is a morphism of algebras.
  h := A.assoc.symm

-- Lean proof of Theorem 6.13 (the adjunction).
/-- Theorem 1: the free and forgetful functors for `T`-algebras form an adjunction. -/
def eilenbergMooreAdjunction
    {C : Type u} [Category.{v} C]
    (T : Monad C) :
    T.free ⊣ T.forget :=
  -- Mathlib stores this adjunction as `T.adj`.
  T.adj

-- Lean proof of Theorem 6.13 (the monad).
/-- The monad defined in `X` by the `T`-algebra adjunction is the given monad. -/
def eilenbergMooreMonad
    {C : Type u} [Category.{v} C]
    (T : Monad C) :
    T.adj.toMonad ≅ T :=
  -- Mathlib gives the isomorphism between the two monads.
  Adjunction.adjToMonadIso T

/-! ## 3. The comparison with algebras -/

-- Lean proof of Theorem 6.17 (the comparison functor).
/-- Theorem 1: the comparison functor from an adjunction to the category of algebras. -/
def comparisonFunctor
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    D ⥤ h.toMonad.Algebra :=
  -- The comparison functor is `Monad.comparison` applied to `h`.
  Monad.comparison h

-- Lean proof of Theorem 6.17 (the forgetful functor).
/-- The comparison functor followed by the forgetful functor is the original
right adjoint. -/
theorem comparisonForget
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    Monad.comparison h ⋙ h.toMonad.forget = G :=
  -- The two functors are definitionally equal.
  rfl

-- Lean proof of Theorem 6.17 (the free functor).
/-- The comparison functor followed by the free functor is the original left adjoint. -/
theorem comparisonFree
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    F ⋙ Monad.comparison h = h.toMonad.free :=
  -- This is Mathlib's left comparison lemma.
  Monad.left_comparison h

end CategoriesBook.Ch6
