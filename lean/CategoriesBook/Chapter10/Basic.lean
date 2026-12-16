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

/-! ## 1. Adjoints and limits -/

section AdjointsLimits

variable {J C : Type*} [Category* J] [Category* C]

/-- The cone over `F` obtained by restricting a cone over the identity functor. -/
def coneOfConeId (F : J ⥤ C) (c : Cone (𝟭 C)) : Cone F where
  pt := c.pt
  π :=
    { app := fun j => c.π.app (F.obj j)
      naturality := fun {j j'} f => by
        rw [Functor.const_obj_map]
        exact (Category.id_comp _).trans (c.w (F.map f)).symm }

/-- Lemma 10.1.1 (Mac Lane, X.1). If `λ : d ⟶ Id_C` is a cone over the identity
functor and `λF` is a limiting cone for `F : J ⥤ C`, then `d` is initial in `C`. -/
def initial_of_cone_id_limit (F : J ⥤ C) (c : Cone (𝟭 C))
    (hc : IsLimit (coneOfConeId F c)) : IsInitial c.pt := by
  have hself : c.π.app c.pt = 𝟙 c.pt := by
    apply hc.hom_ext
    intro j
    change c.π.app c.pt ≫ c.π.app (F.obj j) = 𝟙 c.pt ≫ c.π.app (F.obj j)
    rw [Category.id_comp]
    exact c.w (c.π.app (F.obj j))
  refine IsInitial.ofUniqueHom (fun c' => c.π.app c') ?_
  intro c' f
  calc f = 𝟙 c.pt ≫ f := (Category.id_comp f).symm
    _ = c.π.app c.pt ≫ f := by rw [hself]
    _ = c.π.app c' := c.w f

end AdjointsLimits

/-- Theorem 10.1.2 (Mac Lane, X.1): the comma-category criterion for a left
adjoint. The limit form with preservation of limits is stated in the text. -/
theorem left_adjoint_iff_initial_comma {A X : Type*} [Category* A] [Category* X]
    (G : A ⥤ X) :
    G.IsRightAdjoint ↔ ∀ x : X, HasInitial (StructuredArrow x G) :=
  isRightAdjoint_iff_hasInitial_structuredArrow

/-! ## 2. Weak universality -/

section WeakUniversality

/-- Definition 10.2.1 (Mac Lane, X.2): a weak universal arrow from `x` to `G`. -/
def IsWeakUniversalArrow {A X : Type*} [Category* A] [Category* X]
    (G : A ⥤ X) (x : X) (r : A) (w : x ⟶ G.obj r) : Prop :=
  ∀ (a : A) (f : x ⟶ G.obj a), ∃ f' : r ⟶ a, w ≫ G.map f' = f

/-- Theorem 10.2.2 (Mac Lane, X.2, Freyd): a complete category with small
hom-sets and products and wide equalizers has an initial object if and only if
it has a small weakly initial set. -/
theorem hasInitial_iff_small_weakly_initial_set
    {C : Type u} [Category.{v} C] [HasProducts.{w} C] [HasWideEqualizers.{w} C]
    [LocallySmall.{w} C] :
    HasInitial C ↔
      ∃ (ι : Type w) (B : ι → C), ∀ A : C, ∃ i : ι, Nonempty (B i ⟶ A) := by
  constructor
  · intro h
    refine ⟨ULift.{w} PUnit, fun _ => ⊥_ C, fun A => ?_⟩
    exact ⟨ULift.up PUnit.unit, ⟨initial.to A⟩⟩
  · rintro ⟨ι, B, hB⟩
    obtain ⟨T, hT⟩ := has_weakly_initial_of_weakly_initial_set_and_hasProducts (C := C) hB
    exact hasInitial_of_weakly_initial_and_hasWideEqualizers (C := C) hT

end WeakUniversality

/-! ## 3. The Kan extension -/

section KanExtension

/-- Definition 10.3.1 (Mac Lane, X.3): right Kan extension of `T` along `K`. -/
abbrev IsRightKanExtension {M C A : Type*} [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A} (R : C ⥤ A) (ε : K ⋙ R ⟶ T) : Prop :=
  Functor.IsRightKanExtension R ε

/-- Definition 10.3.1 (continued): left Kan extension of `T` along `K`. -/
abbrev IsLeftKanExtension {M C A : Type*} [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A} (L : C ⥤ A) (η : T ⟶ K ⋙ L) : Prop :=
  Functor.IsLeftKanExtension L η

/-- Theorem 10.3.2 (Mac Lane, X.3): the right Kan extension is computed by
the pointwise limit over `(c ↓ K)`. -/
theorem rightKanExtension_limit_formula {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) (T : M ⥤ A) [K.HasPointwiseRightKanExtension T] :
    (K.pointwiseRightKanExtension T).IsRightKanExtension
      (K.pointwiseRightKanExtensionCounit T) :=
  inferInstance

/-- Formula (10.3.3): the value of the pointwise right Kan extension is a limit. -/
lemma rightKanExtension_obj_eq_limit {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) (T : M ⥤ A) [K.HasPointwiseRightKanExtension T] (c : C) :
    (K.pointwiseRightKanExtension T).obj c =
      limit (StructuredArrow.proj c K ⋙ T) :=
  rfl

/-- Formula (10.3.10): the pointwise left Kan extension is computed by the
colimit over `(K ↓ c)`. -/
theorem leftKanExtension_colimit_formula {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) (T : M ⥤ A) [K.HasPointwiseLeftKanExtension T] :
    (K.pointwiseLeftKanExtension T).IsLeftKanExtension
      (K.pointwiseLeftKanExtensionUnit T) :=
  inferInstance

/-- Formula (10.3.10), explicit value at an object. -/
lemma leftKanExtension_obj_eq_colimit {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) (T : M ⥤ A) [K.HasPointwiseLeftKanExtension T] (c : C) :
    (K.pointwiseLeftKanExtension T).obj c =
      colimit (CostructuredArrow.proj K c ⋙ T) :=
  rfl

/-- Corollary 10.3.3 (Mac Lane, X.3): existence of pointwise limits gives a
right Kan extension. -/
theorem hasRightKanExtension_of_pointwise {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) (T : M ⥤ A) [K.HasPointwiseRightKanExtension T] :
    K.HasRightKanExtension T :=
  inferInstance

/-- Corollary 10.3.3, left Kan version. -/
theorem hasLeftKanExtension_of_pointwise {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) (T : M ⥤ A) [K.HasPointwiseLeftKanExtension T] :
    K.HasLeftKanExtension T :=
  inferInstance

/-- Corollary 10.3.4 (Mac Lane, X.3): if `K` is full and faithful, the counit
of a pointwise right Kan extension is an isomorphism. -/
theorem rightKanExtension_counit_iso_of_full_faithful {M C A : Type*} [Category* M]
    [Category* C] [Category* A] (K : M ⥤ C) (T : M ⥤ A) [K.Full] [K.Faithful]
    [K.HasPointwiseRightKanExtension T] :
    IsIso (K.pointwiseRightKanExtensionCounit T) :=
  (pointwiseRightKanExtensionIsPointwiseRightKanExtension K T).isIso_hom

/-- Corollary 10.3.6 (Mac Lane, X.3): for a full and faithful `K`, a pointwise
right Kan extension of `T` along `K` gives a functor that extends `T` up to
natural isomorphism and is a right Kan extension with that isomorphism as
counit. -/
theorem rightKanExtension_iso_extension_of_full_faithful {M C A : Type*} [Category* M]
    [Category* C] [Category* A] (K : M ⥤ C) (T : M ⥤ A) [K.Full] [K.Faithful]
    [K.HasPointwiseRightKanExtension T] :
    ∃ (R : C ⥤ A) (ε : K ⋙ R ⟶ T), IsIso ε ∧ R.IsRightKanExtension ε :=
  ⟨K.pointwiseRightKanExtension T, K.pointwiseRightKanExtensionCounit T,
    rightKanExtension_counit_iso_of_full_faithful K T,
    rightKanExtension_limit_formula K T⟩

/-- The right Kan extension functor `K.ran` is right adjoint to restriction
along `K` when every functor has a right Kan extension. -/
def kanExtension_ran_adjunction {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) [∀ T : M ⥤ A, K.HasRightKanExtension T] :
    (whiskeringLeft M C A).obj K ⊣ K.ran (H := A) :=
  K.ranAdjunction A

/-- The left Kan extension functor `K.lan` is left adjoint to restriction
along `K` when every functor has a left Kan extension. -/
def kanExtension_lan_adjunction {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) [∀ T : M ⥤ A, K.HasLeftKanExtension T] :
    K.lan (H := A) ⊣ (whiskeringLeft M C A).obj K :=
  K.lanAdjunction A

end KanExtension

/-! ## 4. Kan extensions as coends -/

section Coends

/-- The bijection (10.3.9), `Nat(Lan_K T, S) ≅ Nat(T, S K)`, obtained from the
left Kan extension adjunction. -/
def leftKanExtension_homEquiv {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) [∀ T : M ⥤ A, K.HasLeftKanExtension T]
    (T : M ⥤ A) (S : C ⥤ A) :
    (K.lan.obj T ⟶ S) ≃ (T ⟶ K ⋙ S) :=
  (K.lanAdjunction A).homEquiv T S

/-- The bijection (10.3.2), `Nat(S, Ran_K T) ≅ Nat(S K, T)`, obtained from the
right Kan extension adjunction. -/
def rightKanExtension_homEquiv {M C A : Type*} [Category* M] [Category* C]
    [Category* A] (K : M ⥤ C) [∀ T : M ⥤ A, K.HasRightKanExtension T]
    (S : C ⥤ A) (T : M ⥤ A) :
    (S ⟶ K.ran.obj T) ≃ (K ⋙ S ⟶ T) :=
  ((K.ranAdjunction A).homEquiv S T).symm

end Coends

/-! ## 5. Pointwise Kan extensions -/

section PointwiseKanExtensions

/-- Definition 10.5.1 (Mac Lane, X.5): a functor `G` preserves a right Kan
extension when the image with the image counit is again a right Kan extension. -/
abbrev PreservesRightKanExtension {M C A X : Type*} [Category* M] [Category* C]
    [Category* A] [Category* X] (G : A ⥤ X) (T : M ⥤ A) (K : M ⥤ C) : Prop :=
  Functor.PreservesRightKanExtension G T K

/-- Definition 10.5.2 (Mac Lane, X.5): a right Kan extension is pointwise when
the limit over `(c ↓ K)` exists and gives its value at every `c`. -/
def IsPointwiseRightKanExtension {M C A : Type*} [Category* M] [Category* C]
    [Category* A] {K : M ⥤ C} {T : M ⥤ A} (R : C ⥤ A) (ε : K ⋙ R ⟶ T) : Prop :=
  Nonempty (Functor.RightExtension.mk R ε).IsPointwiseRightKanExtension

/-- Definition 10.5.2, left Kan version. -/
def IsPointwiseLeftKanExtension {M C A : Type*} [Category* M] [Category* C]
    [Category* A] {K : M ⥤ C} {T : M ⥤ A} (L : C ⥤ A) (η : T ⟶ K ⋙ L) : Prop :=
  Nonempty (Functor.LeftExtension.mk L η).IsPointwiseLeftKanExtension

/-- Theorem 10.5.3 (Mac Lane, X.5): a right adjoint preserves right Kan
extensions. -/
theorem rightAdjoint_preserves_rightKanExtension {M C A X : Type*} [Category* M]
    [Category* C] [Category* A] [Category* X]
    (G : A ⥤ X) [G.IsRightAdjoint] (T : M ⥤ A) (K : M ⥤ C) :
    Functor.PreservesRightKanExtension G T K :=
  inferInstance

/-- Dual of the previous theorem: a left adjoint preserves left Kan extensions. -/
theorem leftAdjoint_preserves_leftKanExtension {M C A X : Type*} [Category* M]
    [Category* C] [Category* A] [Category* X]
    (F : A ⥤ X) [F.IsLeftAdjoint] (T : M ⥤ A) (K : M ⥤ C) :
    Functor.PreservesLeftKanExtension F T K :=
  inferInstance

/-- Theorem 10.5.4 (Mac Lane, X.5): `T` has a pointwise right Kan extension
along `K` if and only if the limit of `(c ↓ K) → M → A` exists for every `c`. -/
theorem pointwiseRightKanExtension_exists_iff {M C A : Type*} [Category* M]
    [Category* C] [Category* A] (K : M ⥤ C) (T : M ⥤ A) :
    (∃ (R : C ⥤ A) (ε : K ⋙ R ⟶ T), IsPointwiseRightKanExtension R ε) ↔
      K.HasPointwiseRightKanExtension T := by
  constructor
  · rintro ⟨R, ε, h⟩
    exact Functor.RightExtension.IsPointwiseRightKanExtension.hasPointwiseRightKanExtension h.some
  · intro h
    exact ⟨K.pointwiseRightKanExtension T, K.pointwiseRightKanExtensionCounit T,
      ⟨pointwiseRightKanExtensionIsPointwiseRightKanExtension K T⟩⟩

/-- Theorem 10.5.4, left Kan version. -/
theorem pointwiseLeftKanExtension_exists_iff {M C A : Type*} [Category* M]
    [Category* C] [Category* A] (K : M ⥤ C) (T : M ⥤ A) :
    (∃ (L : C ⥤ A) (η : T ⟶ K ⋙ L), IsPointwiseLeftKanExtension L η) ↔
      K.HasPointwiseLeftKanExtension T := by
  constructor
  · rintro ⟨L, η, h⟩
    exact Functor.LeftExtension.IsPointwiseLeftKanExtension.hasPointwiseLeftKanExtension h.some
  · intro h
    exact ⟨K.pointwiseLeftKanExtension T, K.pointwiseLeftKanExtensionUnit T,
      ⟨pointwiseLeftKanExtensionIsPointwiseLeftKanExtension K T⟩⟩

end PointwiseKanExtensions

/-! ## 6. Density -/

section Density

/-- Definition 10.6.1 (Mac Lane, X.6): a functor `K` is dense when every object
of its target is the canonical colimit of the objects `K m`. -/
abbrev IsDense {M C : Type*} [Category* M] [Category* C] (K : M ⥤ C) : Prop :=
  Functor.IsDense K

/-- Definition 10.6.1 (dual, Mac Lane, X.6): `K` is codense when `K.op` is
dense, equivalently when the canonical limit formula holds. -/
def IsCodense {M C : Type*} [Category* M] [Category* C] (K : M ⥤ C) : Prop :=
  Functor.IsDense K.op

/-- Density is equivalent to the identity functor being a pointwise left Kan
extension of `K` along itself. -/
theorem isDense_iff_pointwiseLeftKanExtension {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    IsDense K ↔
      Nonempty (Functor.LeftExtension.mk (𝟭 C) (Functor.rightUnitor K).inv).IsPointwiseLeftKanExtension :=
  Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension K

/-- Proposition 10.6.2 (Mac Lane, X.6), in dual form: `K` is codense if and
only if the identity functor on the opposite category is a pointwise left Kan
extension of `K.op` along itself. -/
theorem codense_iff_pointwiseLeftKanExtension {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    IsCodense K ↔
      Nonempty (Functor.LeftExtension.mk (𝟭 Cᵒᵖ)
        (Functor.rightUnitor K.op).inv).IsPointwiseLeftKanExtension :=
  Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension K.op

/-- Proposition 10.6.3 (Mac Lane, X.6): `K` is codense if and only if
`c ↦ C(c, K -)` is full and faithful on the opposite category. -/
theorem codense_iff_restrictedYoneda_fullyFaithful {M C : Type*} [Category* M]
    [Category* C] (K : M ⥤ C) [K.Full] :
    IsCodense K ↔ Nonempty (Presheaf.restrictedYoneda K.op).FullyFaithful :=
  Functor.isDense_iff_fullyFaithful_restrictedYoneda (F := K.op)

/-- Corollary 10.6.4 (Mac Lane, X.6): the co-Yoneda embedding is dense, the
dual statement of the Yoneda embedding being codense. -/
theorem coyoneda_isDense {C : Type u} [Category.{v} C] :
    Functor.IsDense (coyoneda.{v} (C := C)) :=
  inferInstance

/-- The Yoneda embedding is dense. -/
theorem yoneda_isDense {C : Type u} [Category.{v} C] :
    Functor.IsDense (yoneda (C := C)) :=
  inferInstance

end Density

/-! ## 7. All concepts are Kan extensions -/

section AllConcepts

/-- The left Kan extension along the identity functor is the functor itself:
`Lan_I T = T` with unit the left unitor. -/
theorem leftKanExtension_id_identity {C A : Type*} [Category* C] [Category* A]
    (T : C ⥤ A) : T.IsLeftKanExtension T.leftUnitor.inv :=
  Functor.isLeftKanExtensionId T

/-- The right Kan extension along the identity functor is the functor itself:
`Ran_I T = T` with counit the left unitor. -/
theorem rightKanExtension_id_identity {C A : Type*} [Category* C] [Category* A]
    (T : C ⥤ A) : T.IsRightKanExtension T.leftUnitor.hom :=
  Functor.isRightKanExtensionId T

/-- Theorem 10.7.1 (Mac Lane, X.7): a functor has a colimit if and only if
it has a left Kan extension along the unique functor to the terminal category. -/
theorem hasColimit_iff_hasLeftKanExtension_star
    {M A : Type*} [Category* M] [Category* A] (T : M ⥤ A) :
    HasColimit T ↔
      (Functor.star M : M ⥤ Discrete PUnit.{1}).HasLeftKanExtension T := by
  let K1 : M ⥤ Discrete PUnit.{1} := Functor.star M
  let e : (Discrete PUnit.{1} ⥤ A) ≌ A := Functor.equiv (C := A)
  let R := (whiskeringLeft M (Discrete PUnit.{1}) A).obj K1
  let α : T ⟶ (𝟭 (M ⥤ A)).obj T := 𝟙 T
  let βiso : R ⋙ 𝟭 (M ⥤ A) ≅ e.functor ⋙ (Functor.const M) :=
    NatIso.ofComponents (fun S => NatIso.ofComponents
      (fun m => Iso.refl (S.obj ⟨⟨⟩⟩))
      (fun f => by
        change S.map (K1.map f) ≫ 𝟙 (S.obj ⟨⟨⟩⟩) = 𝟙 (S.obj ⟨⟨⟩⟩) ≫ 𝟙 (S.obj ⟨⟨⟩⟩)
        rw [Category.comp_id, Category.id_comp]
        have hK : K1.map f = 𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1}) := rfl
        rw [hK]
        exact S.map_id ⟨⟨⟩⟩))
      (fun {S S'} τ => by
        ext m
        change τ.app ⟨⟨⟩⟩ ≫ 𝟙 (S'.obj ⟨⟨⟩⟩) = 𝟙 (S.obj ⟨⟨⟩⟩) ≫ τ.app ⟨⟨⟩⟩
        rw [Category.comp_id, Category.id_comp])
  let β := βiso.hom
  let E₁ : (StructuredArrow T R) ≌ StructuredArrow T (Functor.const M) :=
    (StructuredArrow.map₂ (F := e.functor) (G := 𝟭 (M ⥤ A)) α β).asEquivalence
  rw [hasColimit_iff_hasInitial_cocone T]
  change HasInitial (Cocone T) ↔ HasInitial (StructuredArrow T R)
  exact (Equivalence.hasInitial_iff (Cocone.equivStructuredArrow T)).trans
    (Equivalence.hasInitial_iff E₁).symm

/-- Theorem 10.7.2 (Mac Lane, X.7): if `F` is left adjoint to `G` with counit
`ε`, then `F` is the right Kan extension of `𝟭` along `G` with counit `ε`. -/
theorem adjunction_rightKanExtension_identity {X A : Type*} [Category* X] [Category* A]
    {F : X ⥤ A} {G : A ⥤ X} (adj : F ⊣ G) :
    F.IsRightKanExtension adj.counit := by
  refine ⟨⟨?_⟩⟩
  let Ew : G.RightExtension (𝟭 A) :=
    CostructuredArrow.mk ((adj.whiskerLeft A).counit.app (𝟭 A))
  have hw : IsTerminal Ew :=
    mkTerminalOfRightAdjoint ((whiskeringLeft X A A).obj F) (adj.whiskerLeft A) (𝟭 A)
  have hcomm :
      ((whiskeringLeft A X A).obj G).map (Functor.rightUnitor F).hom ≫ adj.counit =
        (adj.whiskerLeft A).counit.app (𝟭 A) := by
    ext a
    simp [Adjunction.whiskerLeft]
  let e : Ew ≅ (Functor.RightExtension.mk F adj.counit) :=
    CostructuredArrow.isoMk (Functor.rightUnitor F) hcomm
  exact IsTerminal.ofIso hw e

/-- Proposition 10.7.3 (Mac Lane, X.7): the right Kan extension of `𝟭`
along a functor with left adjoint is absolute, so it is preserved by every
functor. -/
def adjunction_rightKanExtension_absolute {X A B : Type*} [Category* X]
    [Category* A] [Category* B] {F : X ⥤ A} {G : A ⥤ X} (adj : F ⊣ G) (H : A ⥤ B) :
    (Functor.RightExtension.mk (F ⋙ H)
      ((Functor.associator G F H).inv ≫ Functor.whiskerRight adj.counit H)).IsUniversal := by
  let w := (adj.whiskerLeft B).counit.app H
  let Ew : G.RightExtension H := CostructuredArrow.mk w
  have hw : IsTerminal Ew :=
    mkTerminalOfRightAdjoint ((whiskeringLeft X A B).obj F) (adj.whiskerLeft B) H
  have hcomm :
      ((whiskeringLeft A X B).obj G).map (𝟙 (F ⋙ H)) ≫
          ((Functor.associator G F H).inv ≫ Functor.whiskerRight adj.counit H) =
        w := by
    ext a
    simp [w, Adjunction.whiskerLeft]
  let e : Ew ≅ Functor.RightExtension.mk (F ⋙ H)
      ((Functor.associator G F H).inv ≫ Functor.whiskerRight adj.counit H) :=
    CostructuredArrow.isoMk (Iso.refl (F ⋙ H)) hcomm
  exact IsTerminal.ofIso hw e

end AllConcepts

end

end CategoriesBook.Ch10
