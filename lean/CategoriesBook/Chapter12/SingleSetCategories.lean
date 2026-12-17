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

Single-set categories and their identity arrows (Mac Lane XII.5).
-/

noncomputable section

namespace CategoriesBook.Ch12

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ## 5. Single-set categories -/

-- Lean definition: single-set category (Definition 12.16).
/-- A category described by its set `X` of arrows alone (Mac Lane XII.5).
The maps `s` and `t` give source and target, and `comp x y h` is the
composite defined when `s x = t y`. -/
structure SingleSetCategory (X : Type u) where
  -- Source and target maps.
  s : X → X
  t : X → X
  -- Composition of `x` and `y`, defined when `s x = t y`.
  comp : (x y : X) → s x = t y → X
  comp_s : ∀ (x y : X) (h : s x = t y),
    s (comp x y h) = s y
  comp_t : ∀ (x y : X) (h : s x = t y),
    t (comp x y h) = t x
  -- Sources and targets are idempotent.
  s_s : ∀ x, s (s x) = s x
  t_s : ∀ x, t (s x) = s x
  t_t : ∀ x, t (t x) = t x
  s_t : ∀ x, s (t x) = t x
  -- The identity laws hold for every arrow.
  comp_s_id : ∀ x, comp x (s x) (by rw [t_s x]) = x
  comp_t_id : ∀ x, comp (t x) x (s_t x) = x
  -- Composition is associative.
  assoc : ∀ {x y z : X} (h1 : s x = t y) (h2 : s y = t z),
    comp x (comp y z h2)
        (by rw [comp_t y z h2]; exact h1) =
      comp (comp x y h1) z
        (by rw [comp_s x y h1]; exact h2)

/-- An arrow whose source is itself also has itself as target. -/
theorem SingleSetCategory.t_eq_of_s_eq
    {X : Type u} (C : SingleSetCategory X) {x : X}
    (h : C.s x = x) : C.t x = x :=
  calc C.t x = C.t (C.s x) := by rw [h]
    _ = C.s x := C.t_s x
    _ = x := h

/-- An arrow whose target is itself also has itself as source. -/
theorem SingleSetCategory.s_eq_of_t_eq
    {X : Type u} (C : SingleSetCategory X) {x : X}
    (h : C.t x = x) : C.s x = x :=
  calc C.s x = C.s (C.t x) := by rw [h]
    _ = C.t x := C.s_t x
    _ = x := h

-- Lean proof of Proposition 12.17 (identity arrows).
/-- An arrow `x` of a single-set category is an identity when `x = s x`, and
this is equivalent to `x = t x` (Mac Lane XII.5). -/
theorem isIdentity_iff
    {X : Type u} (C : SingleSetCategory X) (x : X) :
    C.s x = x ↔ C.t x = x :=
  ⟨C.t_eq_of_s_eq, C.s_eq_of_t_eq⟩

end CategoriesBook.Ch12
