import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Parametrized
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Data.Set.Image

set_option linter.style.haveILetI false

/-!
# Categories for the Working Mathematician — Chapter IV, Lean companion

Adjunctions: the basic definition, the triangular identities, uniqueness
of left adjoints, additive adjoints, and the examples of free modules and
currying.
Each declaration here is cited by a `lean` tag in the LaTeX chapter.
The definitions and main results of Mac Lane's Chapter IV are expressed
through Mathlib's adjunction API (`F ⊣ G`, `Adjunction.homEquiv`, units
and counits), with explicit proofs.
-/

namespace CategoriesBook.Ch4

universe u v

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits

noncomputable section


/-! ## Section 1. Adjunctions -/

-- Lean definition: adjunction (Definition 4.3).
/-- Definition (adjunction). An adjunction from `X` to `A` is a pair of
functors `F : X ⥤ A` and `G : A ⥤ X` with a natural bijection of hom-sets.
Mathlib's `Adjunction` structure records the unit, the counit and the
triangular identities. -/
abbrev adjunctionDef
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    (F : X ⥤ A) (G : A ⥤ X) :=
  F ⊣ G

-- Lean proof of Theorem 4.4 (unit and counit).
/-- Theorem 1: the triangular identities for the unit and the counit. -/
theorem adjunction_unit_counit_identities
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    {F : X ⥤ A} {G : A ⥤ X}
    (adj : F ⊣ G) (x : X) (a : A) :
    F.map (adj.unit.app x) ≫ adj.counit.app (F.obj x) = 𝟙 (F.obj x) ∧
      adj.unit.app (G.obj a) ≫ G.map (adj.counit.app a) = 𝟙 (G.obj a) :=
  ⟨adj.left_triangle_components x, adj.right_triangle_components a⟩

-- Lean proof of Theorem 4.4 (unit and counit).
/-- Theorem 1, formula (4): the right adjunct of `f : F x ⟶ a` is
`G f ∘ η_x`. -/
theorem adjunction_rightAdjunct_eq_unit_comp
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    {F : X ⥤ A} {G : A ⥤ X}
    (adj : F ⊣ G)
    {x : X} {a : A}
    (f : F.obj x ⟶ a) :
    adj.homEquiv x a f = adj.unit.app x ≫ G.map f :=
  Adjunction.homEquiv_unit adj x a f

-- Lean proof of Theorem 4.4 (unit and counit).
/-- Theorem 1, formula (5): the left adjunct of `g : x ⟶ G a` is
`ε_a ∘ F g`. -/
theorem adjunction_leftAdjunct_eq_counit_comp
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    {F : X ⥤ A} {G : A ⥤ X}
    (adj : F ⊣ G)
    {x : X} {a : A}
    (g : x ⟶ G.obj a) :
    (adj.homEquiv x a).symm g = F.map g ≫ adj.counit.app a :=
  Adjunction.homEquiv_counit adj x a g

-- Lean proof of Theorem 4.5 (i): the unit determines the adjunction.
/-- Theorem 2 (i): an adjunction is determined by its unit. -/
theorem adjunction_ext_unit
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    {F : X ⥤ A} {G : A ⥤ X}
    {adj adj' : F ⊣ G}
    (h : adj.unit = adj'.unit) :
    adj = adj' :=
  Adjunction.ext h

-- Lean proof of Corollary 4.6 (uniqueness of left adjoints).
/-- Corollary 1: any two left adjoints of the same functor are naturally
isomorphic. -/
def leftAdjoint_unique
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    {F F' : X ⥤ A} {G : A ⥤ X}
    (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G) :
    F ≅ F' :=
  Adjunction.leftAdjointUniq adj₁ adj₂

-- Lean proof of Theorem 4.8 (the left adjoint of an additive functor is additive).
/-- Theorem 3: the left adjoint of an additive functor is additive, and
the adjunction bijections are isomorphisms of abelian groups. -/
theorem additive_left_adjoint
    {A M : Type u}
    [Category.{v} A] [Category.{v} M]
    [Preadditive A] [Preadditive M]
    {F : M ⥤ A} {G : A ⥤ M}
    (adj : F ⊣ G) [G.Additive] :
    F.Additive ∧
      ∀ (m : M) (a : A) (f f' : F.obj m ⟶ a),
        adj.homEquiv m a (f + f') =
          adj.homEquiv m a f + adj.homEquiv m a f' := by
  -- The left adjoint of an additive functor is additive.
  haveI : F.Additive := Adjunction.left_adjoint_additive adj
  -- The hom equivalences preserve addition.
  exact ⟨inferInstance, fun m a f f' => adj.homAddEquiv_add m a f f'⟩

/-! ## Section 2. Examples of adjoints -/

-- Lean example: the free-forgetful adjunction for modules.
/-- The free-forgetful adjunction for `R`-modules. -/
def freeModuleAdjunction (R : Type u) [Ring R] :
    ModuleCat.free R ⊣ forget (ModuleCat.{u} R) :=
  ModuleCat.adj R

-- Lean example: currying in sets (Example 4.2).
/-- The currying bijection `hom(S × T, R) ≅ hom(S, hom(T, R))` in `Set`. -/
def setCurryEquiv (S T R : Type u) :
    (S × T → R) ≃ (S → T → R) where
  -- Send `f` to the curried map `fun s t => f (s, t)`.
  toFun f s t := f (s, t)
  -- Send `g` back to `fun p => g p.1 p.2`.
  invFun g p := g p.1 p.2
  left_inv f := by
    -- Pair equality reduces to the two projections.
    funext p
    cases p with
    | mk s t => rfl
  right_inv g := rfl

end

end CategoriesBook.Ch4
