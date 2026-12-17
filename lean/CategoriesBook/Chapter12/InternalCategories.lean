import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-!
# Categories for the Working Mathematician — Chapter XII, Lean companion

Internal categories and internal functors in a category (Mac Lane XII.1).
-/

noncomputable section

namespace CategoriesBook.Ch12

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ## 1. Internal categories -/

-- Lean definition: internal category (Definition 12.1).
/-- An internal category in a category `E` (Mac Lane XII.1).

`C0` is the object of objects, `C1` the object of arrows, `i` the identity,
`d0` and `d1` the domain and codomain, and `γ` the composition on the
pullback `P` of `d0` and `d1`. The axioms are the unit, domain, codomain
and associativity laws of a category. -/
structure InternalCategory
    (E : Type u) [Category.{v} E] where
  -- Objects and arrows.
  C0 : E
  C1 : E
  -- Identity, domain, and codomain arrows.
  i : C0 ⟶ C1
  d0 : C1 ⟶ C0
  d1 : C1 ⟶ C0
  -- Composition is defined on the pullback of `d1` and `d0`.
  P : E
  π1 : P ⟶ C1
  π2 : P ⟶ C1
  pullback : IsPullback π1 π2 d1 d0
  γ : P ⟶ C1
  -- The identity is a unit for domain and codomain.
  id_dom : i ≫ d0 = 𝟙 C0
  id_cod : i ≫ d1 = 𝟙 C0
  -- Composition keeps the outer domain and codomain.
  comp_d0 : γ ≫ d0 = π1 ≫ d0
  comp_d1 : γ ≫ d1 = π2 ≫ d1
  -- The right unit law: composing with an identity gives back the arrow.
  unit_right : ∀ {W : E} (f : W ⟶ C1),
    pullback.lift f (f ≫ d1 ≫ i)
      (by rw [Category.assoc, Category.assoc, id_dom, Category.comp_id]) ≫ γ = f
  -- The left unit law.
  unit_left : ∀ {W : E} (f : W ⟶ C1),
    pullback.lift (f ≫ d0 ≫ i) f
      (by rw [Category.assoc, Category.assoc, id_cod, Category.comp_id]) ≫ γ = f
  -- Composition is associative.
  assoc : ∀ {W : E} (f g h : W ⟶ C1)
      (hf : f ≫ d1 = g ≫ d0) (hg : g ≫ d1 = h ≫ d0),
    pullback.lift f (pullback.lift g h hg ≫ γ)
        (by
          -- The two composites agree on the shared endpoint.
          rw [Category.assoc, comp_d0, ← Category.assoc,
            pullback.lift_fst]; exact hf) ≫ γ =
      pullback.lift (pullback.lift f g hf ≫ γ) h
        (by
          -- The other composite agrees too.
          rw [Category.assoc, comp_d1, ← Category.assoc,
            pullback.lift_snd]; exact hg) ≫ γ

/-- The composite of a composable pair in an internal category. -/
def InternalCategory.comp
    {E : Type u} [Category.{v} E] (C : InternalCategory E)
    {W : E} (f g : W ⟶ C.C1) (h : f ≫ C.d1 = g ≫ C.d0) :
    W ⟶ C.C1 :=
  C.pullback.lift f g h ≫ C.γ

-- Lean definition: internal functor (Definition 12.4).
/-- An internal functor between two internal categories in the same category
(Mac Lane XII.1). -/
structure InternalFunctor
    {E : Type u} [Category.{v} E] (C D : InternalCategory E) where
  -- The action on objects and on arrows.
  f0 : C.C0 ⟶ D.C0
  f1 : C.C1 ⟶ D.C1
  -- The functor respects identities, domains, and codomains.
  map_id : C.i ≫ f1 = f0 ≫ D.i
  map_d0 : C.d0 ≫ f0 = f1 ≫ D.d0
  map_d1 : C.d1 ≫ f0 = f1 ≫ D.d1
  -- The functor respects composition.
  map_comp : ∀ {W : E} (f g : W ⟶ C.C1) (h : f ≫ C.d1 = g ≫ C.d0),
    C.comp f g h ≫ f1 =
      D.comp (f ≫ f1) (g ≫ f1)
        (by
          -- Check that the images of `f` and `g` are composable in `D`.
          calc (f ≫ f1) ≫ D.d1 = f ≫ (f1 ≫ D.d1) := Category.assoc f f1 D.d1
            _ = f ≫ (C.d1 ≫ f0) := by rw [← map_d1]
            _ = (f ≫ C.d1) ≫ f0 := (Category.assoc f C.d1 f0).symm
            _ = (g ≫ C.d0) ≫ f0 := by rw [h]
            _ = g ≫ (C.d0 ≫ f0) := Category.assoc g C.d0 f0
            _ = g ≫ (f1 ≫ D.d0) := by rw [map_d0]
            _ = (g ≫ f1) ≫ D.d0 := (Category.assoc g f1 D.d0).symm)

end CategoriesBook.Ch12
