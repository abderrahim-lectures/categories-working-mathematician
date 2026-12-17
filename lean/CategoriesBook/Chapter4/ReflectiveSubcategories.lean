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

Reflective subcategories and equivalences of categories.
This file records the reflection criterion, the counit tests for full and
faithful adjoints, and the two characterizations of an equivalence of categories.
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


/-! ## Section 3. Reflective subcategories -/

-- Lean definition: reflective subcategory (Definition 4.12).
/-- Definition: a functor `K : A ⥤ B` is a reflection when it has a left
adjoint. For a full subcategory inclusion `K`, this is a reflective
subcategory. -/
def IsReflection
    {A B : Type u}
    [Category.{v} A] [Category.{v} B]
    (K : A ⥤ B) :
    Prop :=
  ∃ F : B ⥤ A, Nonempty (F ⊣ K)

-- Lean proof of Theorem 4.10 (i) and (ii).
/-- Theorem 1 (i): the right adjoint `G` is faithful exactly when every
component of the counit is an epimorphism. -/
theorem faithful_iff_counit_epi
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    {F : X ⥤ A} {G : A ⥤ X}
    (adj : F ⊣ G) :
    G.Faithful ↔ ∀ a : A, Epi (adj.counit.app a) :=
  ⟨fun h => by
      -- Faithfulness gives epimorphic counit components.
      have hG : G.Faithful := h
      intro a
      exact @Adjunction.counit_epi_of_R_faithful _ _ _ _ _ _ adj hG a,
   fun h => Adjunction.faithful_R_of_epi_counit_app adj⟩

-- Lean proof of Theorem 4.10 (i) and (ii).
/-- Theorem 1 (ii): the right adjoint `G` is full exactly when every
component of the counit is a split monomorphism. -/
theorem full_iff_counit_splitMono
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    {F : X ⥤ A} {G : A ⥤ X}
    (adj : F ⊣ G) :
    G.Full ↔ ∀ a : A, IsSplitMono (adj.counit.app a) :=
  ⟨fun h => by
      -- Fullness gives split monomorphic counit components.
      have hG : G.Full := h
      intro a
      exact @Adjunction.counit_isSplitMono_of_R_full _ _ _ _ _ _ adj hG a,
   fun h => Adjunction.full_R_of_isSplitMono_counit_app adj⟩

-- Lean proof of Theorem 4.10 (full and faithful case).
/-- Theorem 1 (consequence): `G` is full and faithful exactly when every
component of the counit is an isomorphism. -/
theorem fullyFaithful_iff_counit_isIso
    {X A : Type u}
    [Category.{v} X] [Category.{v} A]
    {F : X ⥤ A} {G : A ⥤ X}
    (adj : F ⊣ G) :
    (G.Full ∧ G.Faithful) ↔ ∀ a : A, IsIso (adj.counit.app a) := by
  constructor
  · rintro ⟨hFull, hFaith⟩
    -- Record fullness and faithfulness as local instances.
    haveI : G.Full := hFull
    haveI : G.Faithful := hFaith
    intro a
    exact inferInstance
  · intro h
    -- An isomorphism of the counit gives fullness and faithfulness.
    constructor
    · exact Adjunction.full_R_of_isSplitMono_counit_app adj
    · exact Adjunction.faithful_R_of_epi_counit_app adj

/-! ## Section 4. Equivalence of categories -/

-- Lean definition: equivalence of categories (Definition 4.17).
/-- Definition: `S : A ⥤ C` is an equivalence of categories when there is a
functor `T : C ⥤ A` with natural isomorphisms `S ⋙ T ≅ 𝟭 A` and
`T ⋙ S ≅ 𝟭 C`. -/
def IsEquivalenceOfCategories
    {A C : Type u}
    [Category.{v} A] [Category.{v} C]
    (S : A ⥤ C) :
    Prop :=
  ∃ T : C ⥤ A, Nonempty (S ⋙ T ≅ 𝟭 A) ∧ Nonempty (T ⋙ S ≅ 𝟭 C)

-- Lean definition: adjoint equivalence (Definition 4.18).
/-- Definition: `F` and `G` form an adjoint equivalence when they are
adjoint and the unit and counit are isomorphisms. -/
def IsAdjointEquivalence
    {C D : Type u}
    [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (G : D ⥤ C) :
    Prop :=
  ∃ adj : F ⊣ G, (∀ X : C, IsIso (adj.unit.app X)) ∧
    (∀ Y : D, IsIso (adj.counit.app Y))

-- Lean proof of Theorem 4.19 (i), (ii) and (iii).
/-- Theorem 1, (i) ⇔ (ii): `S` is an equivalence exactly when it is part of
an adjoint equivalence. -/
theorem equivalence_iff_adjointEquivalence
    {A C : Type u}
    [Category.{v} A] [Category.{v} C]
    (S : A ⥤ C) :
    IsEquivalenceOfCategories S ↔
      ∃ T : C ⥤ A, IsAdjointEquivalence T S := by
  constructor
  · rintro ⟨T, ⟨η⟩, ⟨ε⟩⟩
    -- Build an equivalence of categories and take its adjunction.
    let e : A ≌ C := CategoryTheory.Equivalence.mk S T η.symm ε
    refine ⟨e.inverse, e.symm.toAdjunction, ?_, ?_⟩
    · intro X
      exact inferInstance
    · intro Y
      exact inferInstance
  · rintro ⟨T, adj, hu, hc⟩
    -- The unit and counit isomorphisms come from the adjunction.
    refine ⟨T, ⟨?_, ?_⟩⟩
    · exact ⟨NatIso.ofComponents (fun Y => asIso (adj.counit.app Y))⟩
    · exact ⟨(NatIso.ofComponents (fun X => asIso (adj.unit.app X))).symm⟩

-- Lean proof of Theorem 4.19 (i), (ii) and (iii).
/-- Theorem 1, (i) ⇔ (iii): `S` is an equivalence exactly when it is full,
faithful and essentially surjective. -/
theorem equivalence_iff_full_faithful_essSurj
    {A C : Type u}
    [Category.{v} A] [Category.{v} C]
    (S : A ⥤ C) :
    IsEquivalenceOfCategories S ↔ S.Full ∧ S.Faithful ∧ S.EssSurj := by
  constructor
  · rintro ⟨T, ⟨η⟩, ⟨ε⟩⟩
    -- An equivalence is full, faithful and essentially surjective.
    let e : A ≌ C := CategoryTheory.Equivalence.mk S T η.symm ε
    exact ⟨e.full_functor, e.faithful_functor, e.essSurj_functor⟩
  · rintro ⟨hFull, hFaithful, hEss⟩
    -- Package the three properties as an equivalence.
    have hF : S.Full := hFull
    have hT : S.Faithful := hFaithful
    have hE : S.EssSurj := hEss
    have hEq : S.IsEquivalence := ⟨hT, hF, hE⟩
    let e : A ≌ C := S.asEquivalence
    exact ⟨e.inverse, ⟨e.unitIso.symm⟩, ⟨e.counitIso⟩⟩

end

end CategoriesBook.Ch4
