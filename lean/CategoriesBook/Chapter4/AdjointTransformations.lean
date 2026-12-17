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

Transformations and composition of adjoints: conjugate pairs and parameters.
This file treats conjugate pairs, adjunctions with a parameter, and the
composition of adjunctions and conjugate pairs.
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


/-! ## Section 7. Transformations of adjoints -/

-- Lean proof of Theorem 4.28 (conjugate pairs).
/-- Definition: the conjugate of `σ : F ⟶ F'` for adjunctions `F ⊣ G` and
`F' ⊣ G'` is a natural transformation `G' ⟶ G`. Mathlib's
`conjugateEquiv` makes this a bijection. -/
def conjugatePair
    {C D : Type u}
    [Category.{v} C] [Category.{v} D]
    {F F' : C ⥤ D} {G G' : D ⥤ C}
    (adj : F ⊣ G) (adj' : F' ⊣ G') :
    (F ⟶ F') ≃ (G' ⟶ G) :=
  CategoryTheory.conjugateEquiv adj' adj

-- Lean proof of Theorem 4.28 (conjugate pairs).
/-- Theorem 2, diagram (5): a conjugate pair satisfies the commutativity of
the hom-set square. -/
theorem conjugatePair_homEquiv
    {C D : Type u}
    [Category.{v} C] [Category.{v} D]
    {F F' : C ⥤ D} {G G' : D ⥤ C}
    (adj : F ⊣ G) (adj' : F' ⊣ G')
    (σ : F ⟶ F')
    {x : C} {a : D}
    (f : F'.obj x ⟶ a) :
    adj'.homEquiv x a f ≫ (conjugatePair adj adj' σ).app a =
      adj.homEquiv x a (σ.app x ≫ f) := by
  -- Rewrite the left side with the unit formula and reassociate.
  calc
    adj'.homEquiv x a f ≫ (conjugatePair adj adj' σ).app a
        = (adj'.unit.app x ≫ G'.map f) ≫
            (conjugatePair adj adj' σ).app a := by
          rw [Adjunction.homEquiv_unit adj' x a f]
    _ = adj'.unit.app x ≫
          (G'.map f ≫ (conjugatePair adj adj' σ).app a) := by
          rw [Category.assoc]
    _ = adj'.unit.app x ≫
          ((conjugatePair adj adj' σ).app (F'.obj x) ≫ G.map f) := by
          rw [← NatTrans.naturality (conjugatePair adj adj' σ) f]
    _ = (adj'.unit.app x ≫
          (conjugatePair adj adj' σ).app (F'.obj x)) ≫ G.map f := by
          rw [← Category.assoc]
    _ = (adj.unit.app x ≫ G.map (σ.app x)) ≫ G.map f := by
          exact congrArg (fun h => h ≫ G.map f)
            (CategoryTheory.unit_conjugateEquiv adj' adj σ x)
    _ = adj.unit.app x ≫ G.map (σ.app x) ≫ G.map f := by
          rw [Category.assoc]
    _ = adj.unit.app x ≫ G.map (σ.app x ≫ f) := by
          rw [← G.map_comp]
    _ = adj.homEquiv x a (σ.app x ≫ f) := by
          rw [Adjunction.homEquiv_unit adj x a (σ.app x ≫ f)]

-- Lean proof of Theorem 4.30 (adjunctions with a parameter).
/-- Definition: an adjunction with a parameter `F ⊣₂ G` consists of
adjunctions `F.obj p ⊣ G.obj (op p)` natural in `p`. -/
abbrev parametrizedAdjunctionDef
    {C₁ C₂ C₃ : Type u}
    [Category.{v} C₁]
    [Category.{v} C₂]
    [Category.{v} C₃]
    (F : C₁ ⥤ C₂ ⥤ C₃) (G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂) :=
  F ⊣₂ G

-- Lean proof of Theorem 4.30 (adjunctions with a parameter).
/-- Theorem 3: naturality of the adjunction with a parameter in the
parameter. -/
theorem parametrized_homEquiv_naturality_one
    {C₁ C₂ C₃ : Type u}
    [Category.{v} C₁]
    [Category.{v} C₂]
    [Category.{v} C₃]
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    (adj : F ⊣₂ G)
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ : C₂} {X₃ : C₃}
    (g : (F.obj Y₁).obj X₂ ⟶ X₃) :
    adj.homEquiv ((F.map f₁).app X₂ ≫ g) =
      adj.homEquiv g ≫ (G.map f₁.op).app X₃ :=
  adj.homEquiv_naturality_one f₁ g

-- Lean proof of Theorem 4.30 (adjunctions with a parameter).
/-- Theorem 3: naturality of the adjunction with a parameter in the source
variable. -/
theorem parametrized_homEquiv_naturality_two
    {C₁ C₂ C₃ : Type u}
    [Category.{v} C₁]
    [Category.{v} C₂]
    [Category.{v} C₃]
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    (adj : F ⊣₂ G)
    {X₁ : C₁}
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂)
    {X₃ : C₃}
    (g : (F.obj X₁).obj Y₂ ⟶ X₃) :
    adj.homEquiv ((F.obj X₁).map f₂ ≫ g) = f₂ ≫ adj.homEquiv g :=
  adj.homEquiv_naturality_two f₂ g

-- Lean proof of Theorem 4.30 (adjunctions with a parameter).
/-- Theorem 3: naturality of the adjunction with a parameter in the target
variable. -/
theorem parametrized_homEquiv_naturality_three
    {C₁ C₂ C₃ : Type u}
    [Category.{v} C₁]
    [Category.{v} C₂]
    [Category.{v} C₃]
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    (adj : F ⊣₂ G)
    {X₁ : C₁} {X₂ : C₂}
    {X₃ Y₃ : C₃} (f₃ : X₃ ⟶ Y₃)
    (g : (F.obj X₁).obj X₂ ⟶ X₃) :
    adj.homEquiv (g ≫ f₃) =
      adj.homEquiv g ≫ (G.obj (Opposite.op X₁)).map f₃ :=
  adj.homEquiv_naturality_three f₃ g

/-! ## Section 8. Composition of adjoints -/

-- Lean proof of Theorem 4.32 (composition of adjunctions).
/-- Theorem 1: composition of two adjunctions. -/
def compAdjunction
    {C D E : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [Category.{v} E]
    {F : C ⥤ D} {G : D ⥤ C}
    {H : D ⥤ E} {I : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) :
    F ⋙ H ⊣ I ⋙ G :=
  adj₁.comp adj₂

-- Lean proof of Theorem 4.32 (composition of adjunctions).
/-- Theorem 1: the unit of the composite adjunction is `G η̄ F · η`. -/
theorem compAdjunction_unit
    {C D E : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [Category.{v} E]
    {F : C ⥤ D} {G : D ⥤ C}
    {H : D ⥤ E} {I : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (X : C) :
    (compAdjunction adj₁ adj₂).unit.app X =
      adj₁.unit.app X ≫ G.map (adj₂.unit.app (F.obj X)) :=
  Adjunction.comp_unit_app adj₁ adj₂ X

-- Lean proof of Theorem 4.32 (composition of adjunctions).
/-- Theorem 1: the counit of the composite adjunction is `ε̄ · F̄ ε Ḡ`. -/
theorem compAdjunction_counit
    {C D E : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [Category.{v} E]
    {F : C ⥤ D} {G : D ⥤ C}
    {H : D ⥤ E} {I : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (Y : E) :
    (compAdjunction adj₁ adj₂).counit.app Y =
      H.map (adj₁.counit.app (I.obj Y)) ≫ adj₂.counit.app Y :=
  Adjunction.comp_counit_app adj₁ adj₂ Y

-- Lean proof of Theorem 4.33 (horizontal composition of conjugate pairs).
/-- Theorem 2: horizontal composition of conjugate pairs. -/
theorem conjugate_hcomp
    {X A D : Type u}
    [Category.{v} X]
    [Category.{v} A]
    [Category.{v} D]
    {F F' : X ⥤ A} {G G' : A ⥤ X}
    {Fb Fb' : A ⥤ D} {Gb Gb' : D ⥤ A}
    (adj₁ : F ⊣ G) (adj₁' : F' ⊣ G')
    (adj₂ : Fb ⊣ Gb) (adj₂' : Fb' ⊣ Gb')
    (σ : F ⟶ F') (σb : Fb ⟶ Fb') :
    conjugatePair (adj₁.comp adj₂) (adj₁'.comp adj₂') (σ ◫ σb) =
      conjugatePair adj₂ adj₂' σb ◫ conjugatePair adj₁ adj₁' σ := by
  -- Expand the conjugate pair and apply the whiskering lemmas.
  dsimp [conjugatePair]
  rw [NatTrans.hcomp_eq_whiskerLeft_comp_whiskerRight σ σb]
  rw [← CategoryTheory.conjugateEquiv_comp (adj₁'.comp adj₂')
        (adj₁.comp adj₂') (adj₁.comp adj₂)
        (whiskerRight σ Fb') (whiskerLeft F σb)]
  rw [CategoryTheory.conjugateEquiv_whiskerRight adj₁' adj₁ adj₂' σ]
  rw [CategoryTheory.conjugateEquiv_whiskerLeft adj₂' adj₂ adj₁ σb]
  rw [NatTrans.hcomp_eq_whiskerLeft_comp_whiskerRight]

end

end CategoriesBook.Ch4
