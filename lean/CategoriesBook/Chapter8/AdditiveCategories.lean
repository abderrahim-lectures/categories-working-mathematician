import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Categories for the Working Mathematician — Chapter VIII, Lean companion

Additive categories: zero objects, biproducts and additive functors.

Each declaration here matches a `\lean{...}` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch8

universe u v u' v'

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Preadditive

/-! ## 2. Additive categories -/

-- Lean proof of the zero-object proposition (initial iff terminal).
/-- In an Ab-category, an object is initial if and only if it is terminal. -/
theorem initial_iff_terminal
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    (z : C) :
    Nonempty (IsInitial z) ↔ Nonempty (IsTerminal z) := by
  constructor
  · -- An initial object has one endomorphism, so its identity is zero.
    rintro ⟨h⟩
    have h1 : (𝟙 z : z ⟶ z) = 0 := h.hom_ext (𝟙 z) 0
    -- A zero object is terminal.
    exact ⟨(IsZero.iff_id_eq_zero z).2 h1 |>.isTerminal⟩
  · -- The same argument shows that a terminal object is initial.
    rintro ⟨h⟩
    have h1 : (𝟙 z : z ⟶ z) = 0 := h.hom_ext (𝟙 z) 0
    exact ⟨(IsZero.iff_id_eq_zero z).2 h1 |>.isInitial⟩

-- Lean proof of the zero-object proposition (identity is zero).
/-- In an Ab-category, an object is a zero object exactly when its identity
arrow is the zero arrow. -/
theorem zero_object_iff_identity_zero
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    (z : C) :
    IsZero z ↔ ((𝟙 z : z ⟶ z) = 0) :=
  -- This is Mathlib's characterization of zero objects.
  IsZero.iff_id_eq_zero z

-- Lean definition: biproduct diagram.
/-- A biproduct diagram for two objects `a` and `b`, with middle object `c`. -/
structure BiproductDiagram
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    (a b c : C) where
  /-- The first projection from `c` to `a`. -/
  p1 : c ⟶ a
  /-- The second projection from `c` to `b`. -/
  p2 : c ⟶ b
  /-- The first inclusion from `a` to `c`. -/
  i1 : a ⟶ c
  /-- The second inclusion from `b` to `c`. -/
  i2 : b ⟶ c
  /-- The first inclusion followed by the first projection is the identity. -/
  p1_i1 : i1 ≫ p1 = 𝟙 a
  /-- The second inclusion followed by the second projection is the identity. -/
  p2_i2 : i2 ≫ p2 = 𝟙 b
  /-- The sum of the composites `p1 ≫ i1` and `p2 ≫ i2` is the identity. -/
  sum : p1 ≫ i1 + p2 ≫ i2 = 𝟙 c

-- Lean proof of the product-biproduct theorem.
/-- Two objects have a product if and only if they have a biproduct. -/
theorem hasBinaryProduct_iff_hasBinaryBiproduct
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    (X Y : C) :
    HasBinaryProduct X Y ↔ HasBinaryBiproduct X Y := by
  constructor
  · -- A binary product gives a binary biproduct in an Ab-category.
    intro h
    exact HasBinaryBiproduct.of_hasBinaryProduct X Y
  · -- A binary biproduct is in particular a binary product.
    intro h
    have := h
    exact inferInstance

-- Lean proof of the sum-via-biproduct proposition.
/-- The sum of two parallel arrows is the composite of the diagonal, the
binary biproduct of the arrows, and the codiagonal. -/
theorem add_eq_biprod_diag
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    [HasBinaryBiproducts C]
    {X Y : C}
    (f g : X ⟶ Y) :
    f + g = biprod.lift (𝟙 X) (𝟙 X) ≫ biprod.map f g ≫
      biprod.desc (𝟙 Y) (𝟙 Y) := by
  -- Expand the lift, map and desc of the biproduct.
  rw [biprod.lift_eq, biprod.map_eq, biprod.desc_eq]
  -- Simplify the biproduct identities to the sum `f + g`.
  simp only [Category.id_comp, Category.comp_id, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add, biprod.inl_fst,
    biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
    biprod.inl_fst_assoc, biprod.inl_snd_assoc,
    biprod.inr_fst_assoc, biprod.inr_snd_assoc,
    zero_comp, comp_zero, zero_add, add_zero, add_comm]

-- Lean proof of the additive-functor-biproduct proposition.
/-- A functor between Ab-categories is additive if and only if it preserves
zero arrows and binary biproducts. -/
theorem additive_iff_preserves_binary_biproducts
    {C : Type u}
    [Category.{v} C]
    {D : Type u'}
    [Category.{v'} D]
    [Preadditive C]
    [Preadditive D]
    [HasBinaryBiproducts C]
    (F : C ⥤ D)
    [Functor.PreservesZeroMorphisms F] :
    Functor.Additive F ↔ PreservesBinaryBiproducts F := by
  constructor
  · -- An additive functor preserves binary biproducts.
    intro hF
    let _ : Functor.Additive F := hF
    exact preservesBinaryBiproducts_of_preservesBiproducts F
  · -- A functor that preserves binary biproducts is additive.
    intro hF
    let _ : PreservesBinaryBiproducts F := hF
    exact Functor.additive_of_preservesBinaryBiproducts F

-- Lean definition: abelian category.
/-- A category is abelian when it carries an abelian category structure. -/
def IsAbelianCategory
    (C : Type u)
    [Category.{v} C] :
    Prop :=
  -- We only need the existence of an `Abelian C` instance.
  Nonempty (Abelian C)

end CategoriesBook.Ch8
