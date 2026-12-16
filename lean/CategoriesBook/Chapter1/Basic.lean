import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.SingleObj

/-!
# Categories for the Working Mathematician — Chapter I, Lean companion

Each declaration here matches a `\lean{...}` tag in the LaTeX chapter: the
definitions, the examples, and the propositions with their proofs.
-/

namespace CategoriesBook.Ch1

universe u v

open CategoryTheory

/-! ## 1. Categories: basic examples -/

-- Mathlib already has this instance; the name makes it easy to cite.
-- Lean example: sets and functions.
/-- Example (Set). The category of types and functions. -/
def setCategory :
    CategoryTheory.Category (Type u) :=
  inferInstance

-- A preorder gives the only possible instance on that type.
-- Lean example: preorders.
/-- Example (preorder). A preorder, viewed as a category. -/
def preorderCategory
    (P : Type u)
    [Preorder P] :
    CategoryTheory.Category P :=
  inferInstance

-- The single object carries the elements of the monoid as its arrows.
-- Lean example: monoids.
/-- Example (monoid). A monoid is a category with one object. -/
def monoidCategory
    (M : Type u)
    [Monoid M] :
    CategoryTheory.Category (CategoryTheory.SingleObj M) :=
  inferInstance

/-! ## 4. Natural transformations -/

-- Mathlib calls the identity natural transformation `NatTrans.id`.
-- Lean example: identity natural transformations.
/-- Every functor has an identity natural transformation. -/
def idNatTrans
    {C : Type u}
    [CategoryTheory.Category.{v} C]
    {D : Type u}
    [CategoryTheory.Category.{v} D]
    (F : CategoryTheory.Functor C D) :
    CategoryTheory.NatTrans F F :=
  CategoryTheory.NatTrans.id F

-- Lean example: component of the identity natural transformation.
/-- The component of the identity natural transformation is an identity arrow. -/
theorem idNatTrans_app
    {C : Type u}
    [CategoryTheory.Category.{v} C]
    {D : Type u}
    [CategoryTheory.Category.{v} D]
    (F : CategoryTheory.Functor C D)
    (X : C) :
    (idNatTrans F).app X = 𝟙 (F.obj X) :=
  CategoryTheory.NatTrans.id_app' F X

/-! ## 5. Monics, epis and inverses -/

section MonicsEpis

variable {C : Type u} [CategoryTheory.Category.{v} C]
variable {X Y Z : C}

-- Lean proof of Definition def:iso (uniqueness of the inverse).
/-- Two inverses of the same arrow are equal. -/
theorem inverse_unique
    {f : X ⟶ Y}
    {g h : Y ⟶ X}
    (hg : f ≫ g = 𝟙 X)
    (hg' : g ≫ f = 𝟙 Y)
    (hh : f ≫ h = 𝟙 X)
    (hh' : h ≫ f = 𝟙 Y) :
    g = h := by
  -- Expand 𝟙 X with hh, regroup, then use hg' to get g ≫ f = 𝟙 Y.
  calc
    g = g ≫ 𝟙 X := (Category.comp_id g).symm
    _ = g ≫ (f ≫ h) := by rw [hh]
    _ = (g ≫ f) ≫ h := (Category.assoc g f h).symm
    _ = 𝟙 Y ≫ h := by rw [hg']
    _ = h := Category.id_comp h

-- Lean proof of Proposition prop:mono-epi-composite (composite of two monics).
/-- The composite of two monics is monic (the Mac Lane Exercise 2, mono part). -/
theorem mono_comp
    {f : X ⟶ Y}
    {g : Y ⟶ Z}
    [Mono f]
    [Mono g] :
    Mono (f ≫ g) where
  right_cancellation {W} a b hab := by
    -- Regroup a ≫ (f ≫ g) and b ≫ (f ≫ g), then cancel g.
    have h1 : (a ≫ f) ≫ g = (b ≫ f) ≫ g := by
      rw [Category.assoc, Category.assoc]
      exact hab
    -- Cancel f to finish.
    have h2 : a ≫ f = b ≫ f :=
      Mono.right_cancellation (a ≫ f) (b ≫ f) h1
    exact Mono.right_cancellation a b h2

-- Lean proof of Proposition prop:mono-epi-composite (first factor of a monic composite is monic).
/-- If a composite `f ≫ g` is monic, then `f` is monic (Exercise 3). -/
theorem mono_of_comp_mono
    {f : X ⟶ Y}
    {g : Y ⟶ Z}
    [Mono (f ≫ g)] :
    Mono f where
  right_cancellation {W} a b hab := by
    -- It is enough to prove the goal for the composite f ≫ g.
    apply Mono.right_cancellation (f := f ≫ g) a b
    -- Regroup both sides and apply the equality a ≫ f = b ≫ f.
    calc
      a ≫ (f ≫ g) = (a ≫ f) ≫ g := (Category.assoc a f g).symm
      _ = (b ≫ f) ≫ g := by rw [hab]
      _ = b ≫ (f ≫ g) := Category.assoc b f g

-- Lean proof of Proposition prop:section-retraction (left inverse gives monic).
/-- An arrow with a left inverse (a retraction) is monic. -/
theorem mono_of_retraction
    {f : X ⟶ Y}
    {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 X) :
    Mono f where
  right_cancellation {W} u v huv := by
    -- Insert 𝟙 X and the left inverse f ≫ g, then cancel.
    calc
      u = u ≫ 𝟙 X := (Category.comp_id u).symm
      _ = u ≫ (f ≫ g) := by rw [h]
      _ = (u ≫ f) ≫ g := (Category.assoc u f g).symm
      _ = (v ≫ f) ≫ g := by rw [huv]
      _ = v ≫ (f ≫ g) := Category.assoc v f g
      _ = v ≫ 𝟙 X := by rw [h]
      _ = v := Category.comp_id v

-- Lean proof of Proposition prop:section-retraction (right inverse gives epi).
/-- An arrow with a right inverse (a section) is epi. -/
theorem epi_of_section
    {f : X ⟶ Y}
    {s : Y ⟶ X}
    (h : s ≫ f = 𝟙 Y) :
    Epi f where
  left_cancellation {Z} a b hab := by
    -- Insert 𝟙 Y and the right inverse s ≫ f, then cancel.
    calc
      a = 𝟙 Y ≫ a := (Category.id_comp a).symm
      _ = (s ≫ f) ≫ a := by rw [h]
      _ = s ≫ (f ≫ a) := Category.assoc s f a
      _ = s ≫ (f ≫ b) := by rw [hab]
      _ = (s ≫ f) ≫ b := (Category.assoc s f b).symm
      _ = 𝟙 Y ≫ b := by rw [h]
      _ = b := Category.id_comp b

end MonicsEpis

end CategoriesBook.Ch1
