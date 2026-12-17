import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.Hom
import Mathlib.CategoryTheory.EpiMono

/-!
# Categories for the Working Mathematician — Chapter II, Lean companion

Duality, opposites and contravariance: the dual statements for monics and
epis, the opposite category and opposite functor, and the hom-functors.
Each declaration matches a `lean` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch2

universe u v

open CategoryTheory Opposite

/-! ## 1. Duality -/

-- Lean proof of Proposition 2.4 (duality for monics and epis).
/-- Dual statement: `f` is epi if and only if `f.op` is mono. -/
theorem mono_op_iff_epi
    {C : Type u}
    [Category.{v} C]
    {X Y : C}
    (f : X ⟶ Y) :
    Mono f.op ↔ Epi f := by
  -- Prove the two directions separately.
  constructor
  · -- If `f.op` is mono, then `f` is epi.
    intro h
    -- Unop the epi statement for `f.op`.
    have h' : Epi f.op.unop := CategoryTheory.unop_epi_of_mono f.op
    have hf : f.op.unop = f := Quiver.Hom.unop_op f
    rw [hf] at h'
    exact h'
  · -- If `f` is epi, then `f.op` is mono.
    intro h
    exact CategoryTheory.op_mono_of_epi f

-- Lean proof of Proposition 2.4 (duality for monics and epis).
/-- Dual statement: `f.op` is epi if and only if `f` is mono. -/
theorem epi_op_iff_mono
    {C : Type u}
    [Category.{v} C]
    {X Y : C}
    (f : X ⟶ Y) :
    Epi f.op ↔ Mono f :=
  CategoryTheory.op_epi_iff f

-- Lean definition: opposite category.
/-- The dual of the dual is the original category, up to equivalence. -/
def doubleOppositeEquivalence
    (C : Type u)
    [Category.{v} C] :
    Cᵒᵖᵒᵖ ≌ C :=
  CategoryTheory.opOpEquivalence C

/-! ## 2. Contravariance and Opposites -/

-- Lean definition: opposite category.
/-- The opposite category `Cᵒᵖ` of a category `C`. -/
abbrev oppositeCategory
    (C : Type u)
    [Category.{v} C] :=
  Cᵒᵖ

-- Lean definition: opposite functor.
/-- A functor `F : C ⥤ D` induces a functor `F.op : Cᵒᵖ ⥤ Dᵒᵖ`. -/
def oppositeFunctor
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    (F : C ⥤ D) :
    Cᵒᵖ ⥤ Dᵒᵖ :=
  F.op

-- Lean definition: contravariant functor.
/-- A contravariant functor on `C` with values in `B`, written as a functor
`Cᵒᵖ ⥤ B`. -/
abbrev contravariantFunctor
    (C B : Type u)
    [Category.{v} C]
    [Category.{v} B] :=
  Cᵒᵖ ⥤ B

-- Lean definition: the hom bifunctor.
/-- The hom pairing `Cᵒᵖ × C ⥤ Type v`, contravariant in the first and
covariant in the second variable. -/
def homBifunctor
    (C : Type u)
    [Category.{v} C] :
    Cᵒᵖ × C ⥤ Type v :=
  CategoryTheory.Functor.hom C

-- Lean definition: hom-functors.
/-- The covariant hom-functor `C(a, -)` for a fixed object `a`. -/
def homCovariant
    (C : Type u)
    [Category.{v} C]
    (a : C) :
    C ⥤ Type v :=
  CategoryTheory.Prod.sectR (Opposite.op a) C ⋙ CategoryTheory.Functor.hom C

-- Lean definition: hom-functors.
/-- The contravariant hom-functor `C(-, b)`, written as a functor on `Cᵒᵖ`. -/
def homContravariant
    (C : Type u)
    [Category.{v} C]
    (b : C) :
    Cᵒᵖ ⥤ Type v :=
  CategoryTheory.Prod.sectL Cᵒᵖ b ⋙ CategoryTheory.Functor.hom C

-- Lean example: contravariant power-set functor.
/-- The contravariant power-set functor on types. -/
def contravariantPowerSet :
    (Type u)ᵒᵖ ⥤ Type u where
  obj X := Set X.unop
  map {X Y} f := ↾(fun S : Set X.unop => f.unop ⁻¹' S)
  -- Check the identity law pointwise in a set `S`.
  map_id X := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext S
    ext x
    exact Iff.rfl
  -- Check the composition law pointwise in a set `S`.
  map_comp {X Y Z} f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext S
    ext x
    rw [unop_comp]
    exact Iff.rfl

end CategoriesBook.Ch2
