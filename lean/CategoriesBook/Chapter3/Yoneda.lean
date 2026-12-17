import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda

/-!
# Categories for the Working Mathematician — Chapter III, Lean companion

This file holds the Yoneda lemma, the Yoneda functor and the dual Yoneda
functor of Chapter III, "Universals and Limits".
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace CategoriesBook.Ch3

universe u v

/-! ## 2. The Yoneda lemma -/

section Yoneda

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

-- Lean proof of the Yoneda lemma.
/-- The Yoneda lemma: natural transformations from `D(r, -)` to `K`
correspond to elements of `K r`. -/
def yoneda_lemma
    {K : D ⥤ Type v} {r : D} :
    (coyoneda.obj (op r) ⟶ K) ≃ K.obj r :=
  coyonedaEquiv

-- Lean proof of the Yoneda lemma.
/-- The equivalence of the Yoneda lemma sends `α` to `α.app r (𝟙 r)`. -/
theorem yoneda_lemma_apply
    {K : D ⥤ Type v} {r : D}
    (α : coyoneda.obj (op r) ⟶ K) :
    coyonedaEquiv α = α.app r (𝟙 r) :=
  coyonedaEquiv_apply α

-- Lean proof of the naturality of the Yoneda map.
/-- Naturality of the Yoneda lemma in the object `r`. -/
theorem yoneda_lemma_naturality
    {K : D ⥤ Type v} {r r' : D} (f : r ⟶ r')
    (α : coyoneda.obj (op r) ⟶ K) :
    K.map f (coyonedaEquiv α) =
      coyonedaEquiv (coyoneda.map f.op ≫ α) :=
  coyonedaEquiv_naturality α f

-- Lean proof of the naturality of the Yoneda map.
/-- Naturality of the Yoneda lemma in the functor `K`. -/
theorem yoneda_lemma_naturality_K
    {K K' : D ⥤ Type v} {r : D}
    (F : K ⟶ K') (α : coyoneda.obj (op r) ⟶ K) :
    coyonedaEquiv (α ≫ F) = F.app r (coyonedaEquiv α) :=
  coyonedaEquiv_comp α F

-- Lean proof of the Yoneda corollary.
/-- Every natural transformation `D(r, -) ⟶ D(s, -)` comes from a unique
arrow `s ⟶ r`. -/
theorem yoneda_corollary
    (r s : D) (α : coyoneda.obj (op r) ⟶ coyoneda.obj (op s)) :
    ∃! h : s ⟶ r, coyoneda.map h.op = α := by
  let g : op r ⟶ op s := (Coyoneda.fullyFaithful (C := D)).preimage α
  refine ⟨g.unop, ?_, ?_⟩
  · change coyoneda.map g.unop.op = α
    rw [Quiver.Hom.op_unop g]
    -- The preimage of `α` maps back to `α`.
    exact (Coyoneda.fullyFaithful (C := D)).map_preimage α
  · intro h hh
    -- Compare preimages under the fully faithful functor.
    have hpre := (Coyoneda.fullyFaithful (C := D)).preimage_map h.op
    rw [hh] at hpre
    have hpre' := congrArg Quiver.Hom.unop hpre
    rw [Quiver.Hom.unop_op] at hpre'
    exact hpre'.symm

-- Lean definition: the Yoneda functor.
/-- The Yoneda functor `D^op ⥤ Set^D`, sending `r` to `D(r, -)`. -/
def yonedaFunctor : Dᵒᵖ ⥤ D ⥤ Type v :=
  coyoneda

-- Lean definition: the Yoneda functor.
/-- The Yoneda functor is fully faithful. -/
def yonedaFunctor_fullyFaithful :
    (yonedaFunctor (D := D)).FullyFaithful :=
  Coyoneda.fullyFaithful

-- Lean definition: the Yoneda functor.
/-- The dual Yoneda functor `D ⥤ Set^{D^op}`, sending `s` to `D(-, s)`. -/
def dualYonedaFunctor : D ⥤ Dᵒᵖ ⥤ Type v :=
  yoneda

-- Lean definition: the Yoneda functor.
/-- The dual Yoneda functor is fully faithful. -/
def dualYonedaFunctor_fullyFaithful :
    (dualYonedaFunctor (D := D)).FullyFaithful :=
  Yoneda.fullyFaithful

end Yoneda

end CategoriesBook.Ch3
