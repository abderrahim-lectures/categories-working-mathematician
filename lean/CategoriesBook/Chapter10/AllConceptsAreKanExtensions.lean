import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda
import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.PUnit

/-!
# Categories for the Working Mathematician — Chapter X, Lean companion

Each declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch10

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open Opposite

universe u v w

noncomputable section

/-! ## 7. All concepts are Kan extensions -/

section AllConcepts

-- Lean proof of Proposition 10.43 (left Kan extension along the identity).
/-- The left Kan extension along the identity functor is the functor itself:
`Lan_I T = T` with unit the left unitor. -/
theorem leftKanExtension_id_identity
    {C A : Type*} [Category* C] [Category* A]
    (T : C ⥤ A) :
    T.IsLeftKanExtension T.leftUnitor.inv :=
  -- The library gives this identity Kan extension.
  Functor.isLeftKanExtensionId T

-- Lean proof of Proposition 10.43 (right Kan extension along the identity).
/-- The right Kan extension along the identity functor is the functor itself:
`Ran_I T = T` with counit the left unitor. -/
theorem rightKanExtension_id_identity
    {C A : Type*} [Category* C] [Category* A]
    (T : C ⥤ A) :
    T.IsRightKanExtension T.leftUnitor.hom :=
  -- The library gives this identity Kan extension.
  Functor.isRightKanExtensionId T

-- Lean proof of Theorem 10.38 (colimits as left Kan extensions).
/-- Theorem 10.7.1 (Mac Lane, X.7): a functor has a colimit if and only if
it has a left Kan extension along the unique functor to the terminal category. -/
theorem hasColimit_iff_hasLeftKanExtension_star
    {M A : Type*} [Category* M] [Category* A]
    (T : M ⥤ A) :
    HasColimit T ↔
      (Functor.star M : M ⥤ Discrete PUnit.{1}).HasLeftKanExtension T := by
  -- The unique functor to the terminal category.
  let K1 : M ⥤ Discrete PUnit.{1} := Functor.star M
  -- The equivalence between functors from the terminal category and objects.
  let e : (Discrete PUnit.{1} ⥤ A) ≌ A := Functor.equiv (C := A)
  -- Restriction along `K1`.
  let R := (whiskeringLeft M (Discrete PUnit.{1}) A).obj K1
  -- The identity natural transformation on `T`.
  let α : T ⟶ (𝟭 (M ⥤ A)).obj T := 𝟙 T
  -- Restriction along `K1` agrees with the constant functor up to isomorphism.
  let βiso : R ⋙ 𝟭 (M ⥤ A) ≅ e.functor ⋙ (Functor.const M) :=
    NatIso.ofComponents
      (fun S =>
        NatIso.ofComponents
          (fun m => Iso.refl (S.obj ⟨⟨⟩⟩))
          (fun f => by
            change S.map (K1.map f) ≫ 𝟙 (S.obj ⟨⟨⟩⟩) =
              𝟙 (S.obj ⟨⟨⟩⟩) ≫ 𝟙 (S.obj ⟨⟨⟩⟩)
            rw [Category.comp_id, Category.id_comp]
            have hK : K1.map f = 𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1}) := rfl
            rw [hK]
            exact S.map_id ⟨⟨⟩⟩))
      (fun {S S'} τ => by
        ext m
        change τ.app ⟨⟨⟩⟩ ≫ 𝟙 (S'.obj ⟨⟨⟩⟩) =
          𝟙 (S.obj ⟨⟨⟩⟩) ≫ τ.app ⟨⟨⟩⟩
        rw [Category.comp_id, Category.id_comp])
  let β := βiso.hom
  -- Transport the initial-object condition along the two equivalences.
  let E₁ : (StructuredArrow T R) ≌ StructuredArrow T (Functor.const M) :=
    (StructuredArrow.map₂
      (F := e.functor) (G := 𝟭 (M ⥤ A)) α β).asEquivalence
  rw [hasColimit_iff_hasInitial_cocone T]
  change HasInitial (Cocone T) ↔ HasInitial (StructuredArrow T R)
  exact
    (Equivalence.hasInitial_iff (Cocone.equivStructuredArrow T)).trans
      (Equivalence.hasInitial_iff E₁).symm

-- Lean proof of Theorem 10.39 (adjunctions as right Kan extensions).
/-- Theorem 10.7.2 (Mac Lane, X.7): if `F` is left adjoint to `G` with counit
`ε`, then `F` is the right Kan extension of `𝟭` along `G` with counit `ε`. -/
theorem adjunction_rightKanExtension_identity
    {X A : Type*} [Category* X] [Category* A]
    {F : X ⥤ A} {G : A ⥤ X}
    (adj : F ⊣ G) :
    F.IsRightKanExtension adj.counit := by
  -- The universal object is the counit on the identity functor.
  refine ⟨⟨?_⟩⟩
  let Ew : G.RightExtension (𝟭 A) :=
    CostructuredArrow.mk ((adj.whiskerLeft A).counit.app (𝟭 A))
  -- It is terminal by the right adjoint criterion.
  have hw : IsTerminal Ew :=
    mkTerminalOfRightAdjoint
      ((whiskeringLeft X A A).obj F) (adj.whiskerLeft A) (𝟭 A)
  -- The comparison morphism commutes with the counit.
  have hcomm :
      ((whiskeringLeft A X A).obj G).map (Functor.rightUnitor F).hom ≫
          adj.counit =
        (adj.whiskerLeft A).counit.app (𝟭 A) := by
    ext a
    simp [Adjunction.whiskerLeft]
  -- Transport terminality along the isomorphism.
  let e : Ew ≅ (Functor.RightExtension.mk F adj.counit) :=
    CostructuredArrow.isoMk (Functor.rightUnitor F) hcomm
  exact IsTerminal.ofIso hw e

-- Lean proof of Proposition 10.42 (absolute right Kan extensions).
/-- Proposition 10.7.3 (Mac Lane, X.7): the right Kan extension of `𝟭`
along a functor with left adjoint is absolute, so it is preserved by every
functor. -/
def adjunction_rightKanExtension_absolute
    {X A B : Type*}
    [Category* X] [Category* A] [Category* B]
    {F : X ⥤ A} {G : A ⥤ X}
    (adj : F ⊣ G) (H : A ⥤ B) :
    (Functor.RightExtension.mk (F ⋙ H)
      ((Functor.associator G F H).inv ≫
        Functor.whiskerRight adj.counit H)).IsUniversal := by
  -- The universal object is the counit on `H`.
  let w := (adj.whiskerLeft B).counit.app H
  let Ew : G.RightExtension H := CostructuredArrow.mk w
  -- It is terminal by the right adjoint criterion.
  have hw : IsTerminal Ew :=
    mkTerminalOfRightAdjoint
      ((whiskeringLeft X A B).obj F) (adj.whiskerLeft B) H
  -- The comparison morphism commutes with the counit.
  have hcomm :
      ((whiskeringLeft A X B).obj G).map (𝟙 (F ⋙ H)) ≫
          ((Functor.associator G F H).inv ≫
            Functor.whiskerRight adj.counit H) =
        w := by
    ext a
    simp [w, Adjunction.whiskerLeft]
  -- Transport terminality along the isomorphism.
  let e : Ew ≅
      Functor.RightExtension.mk (F ⋙ H)
        ((Functor.associator G F H).inv ≫
          Functor.whiskerRight adj.counit H) :=
    CostructuredArrow.isoMk (Iso.refl (F ⋙ H)) hcomm
  exact IsTerminal.ofIso hw e

end AllConcepts

end

end CategoriesBook.Ch10
