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
        -- The constant functor maps every morphism to an identity.
        rw [Functor.const_obj_map]
        -- Use the cone condition for `c` at the morphism `F.map f`.
        exact (Category.id_comp _).trans (c.w (F.map f)).symm }

-- Lean proof of Lemma 10.1 (initial object from a limiting cone).
/-- Lemma 10.1.1 (Mac Lane, X.1). If `λ : d ⟶ Id_C` is a cone over the identity
functor and `λF` is a limiting cone for `F : J ⥤ C`, then `d` is initial in `C`. -/
def initial_of_cone_id_limit
    (F : J ⥤ C)
    (c : Cone (𝟭 C))
    (hc : IsLimit (coneOfConeId F c)) :
    IsInitial c.pt := by
  -- Show that the component of `c` at the cone point is the identity.
  have hself : c.π.app c.pt = 𝟙 c.pt := by
    -- Check equality on every component of the limit cone.
    apply hc.hom_ext
    intro j
    change c.π.app c.pt ≫ c.π.app (F.obj j) = 𝟙 c.pt ≫ c.π.app (F.obj j)
    rw [Category.id_comp]
    exact c.w (c.π.app (F.obj j))
  -- The unique map to an object `c'` is the component `c.π.app c'`.
  refine IsInitial.ofUniqueHom (fun c' => c.π.app c') ?_
  intro c' f
  -- Use `hself` and the cone condition to identify `f`.
  calc f = 𝟙 c.pt ≫ f := (Category.id_comp f).symm
    _ = c.π.app c.pt ≫ f := by rw [hself]
    _ = c.π.app c' := c.w f

end AdjointsLimits

-- Lean proof of Theorem 10.2 (comma-category criterion).
/-- Theorem 10.1.2 (Mac Lane, X.1): the comma-category criterion for a left
adjoint. The limit form with preservation of limits is stated in the text. -/
theorem left_adjoint_iff_initial_comma
    {A X : Type*} [Category* A] [Category* X]
    (G : A ⥤ X) :
    G.IsRightAdjoint ↔ ∀ x : X, HasInitial (StructuredArrow x G) :=
  -- This is the library form of the comma-category criterion.
  isRightAdjoint_iff_hasInitial_structuredArrow

/-! ## 2. Weak universality -/

section WeakUniversality

-- Lean definition: weak universal arrow (Definition 10.3).
/-- Definition 10.2.1 (Mac Lane, X.2): a weak universal arrow from `x` to `G`.
It is a pair `(r, w)` such that every map `f : x ⟶ G.obj a` factors as
`w ≫ G.map f'` for some `f' : r ⟶ a`. -/
def IsWeakUniversalArrow
    {A X : Type*} [Category* A] [Category* X]
    (G : A ⥤ X) (x : X) (r : A) (w : x ⟶ G.obj r) :
    Prop :=
  -- Every map out of `x` factors through `w`.
  ∀ (a : A) (f : x ⟶ G.obj a), ∃ f' : r ⟶ a, w ≫ G.map f' = f

-- Lean proof of Theorem 10.4 (Freyd's criterion).
/-- Theorem 10.2.2 (Mac Lane, X.2, Freyd): a complete category with small
hom-sets and products and wide equalizers has an initial object if and only if
it has a small weakly initial set. -/
theorem hasInitial_iff_small_weakly_initial_set
    {C : Type u} [Category.{v} C]
    [HasProducts.{w} C] [HasWideEqualizers.{w} C]
    [LocallySmall.{w} C] :
    HasInitial C ↔
      ∃ (ι : Type w) (B : ι → C), ∀ A : C, ∃ i : ι, Nonempty (B i ⟶ A) := by
  constructor
  · -- An initial object gives a weakly initial set with one element.
    intro h
    refine ⟨ULift.{w} PUnit, fun _ => ⊥_ C, fun A => ?_⟩
    exact ⟨ULift.up PUnit.unit, ⟨initial.to A⟩⟩
  · -- A weakly initial set and wide equalizers give an initial object.
    rintro ⟨ι, B, hB⟩
    obtain ⟨T, hT⟩ :=
      has_weakly_initial_of_weakly_initial_set_and_hasProducts
        (C := C) hB
    exact
      hasInitial_of_weakly_initial_and_hasWideEqualizers (C := C) hT

end WeakUniversality

/-! ## 3. The Kan extension -/

section KanExtension

-- Lean definition: right Kan extension (Definition 10.5).
/-- Definition 10.3.1 (Mac Lane, X.3): a right Kan extension `R` of `T`
along `K`, with counit `ε : K ⋙ R ⟶ T`. -/
abbrev IsRightKanExtension
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A}
    (R : C ⥤ A) (ε : K ⋙ R ⟶ T) :
    Prop :=
  Functor.IsRightKanExtension R ε

-- Lean definition: left Kan extension (Definition 10.12).
/-- Definition 10.3.1 (continued): a left Kan extension `L` of `T` along `K`,
with unit `η : T ⟶ K ⋙ L`. -/
abbrev IsLeftKanExtension
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A}
    (L : C ⥤ A) (η : T ⟶ K ⋙ L) :
    Prop :=
  Functor.IsLeftKanExtension L η

-- Lean proof of Theorem 10.8 (right Kan extension as a pointwise limit).
/-- Theorem 10.3.2 (Mac Lane, X.3): the right Kan extension is computed by
the pointwise limit over `(c ↓ K)`. The pointwise right Kan extension is a
right Kan extension. -/
theorem rightKanExtension_limit_formula
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseRightKanExtension T] :
    (K.pointwiseRightKanExtension T).IsRightKanExtension
      (K.pointwiseRightKanExtensionCounit T) :=
  inferInstance

-- Lean proof of Theorem 10.8 (the value at an object).
/-- Formula (10.3.3): the value of the pointwise right Kan extension at `c`
is the limit of `T` over `(c ↓ K)`. -/
lemma rightKanExtension_obj_eq_limit
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseRightKanExtension T]
    (c : C) :
    (K.pointwiseRightKanExtension T).obj c =
      limit (StructuredArrow.proj c K ⋙ T) :=
  -- Both sides are definitionally equal.
  rfl

-- Lean proof of Theorem 10.14 (left Kan extension as a pointwise colimit).
/-- Formula (10.3.10): the pointwise left Kan extension is computed by the
colimit over `(K ↓ c)`. It is a left Kan extension. -/
theorem leftKanExtension_colimit_formula
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseLeftKanExtension T] :
    (K.pointwiseLeftKanExtension T).IsLeftKanExtension
      (K.pointwiseLeftKanExtensionUnit T) :=
  inferInstance

-- Lean proof of Theorem 10.14 (the value at an object).
/-- Formula (10.3.10), explicit value at an object: the value of the
pointwise left Kan extension at `c` is the colimit over `(K ↓ c)`. -/
lemma leftKanExtension_obj_eq_colimit
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseLeftKanExtension T]
    (c : C) :
    (K.pointwiseLeftKanExtension T).obj c =
      colimit (CostructuredArrow.proj K c ⋙ T) :=
  -- Both sides are definitionally equal.
  rfl

-- Lean proof of Corollary 10.9 (existence of right Kan extensions).
/-- Corollary 10.3.3 (Mac Lane, X.3): existence of pointwise limits gives a
right Kan extension. -/
theorem hasRightKanExtension_of_pointwise
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseRightKanExtension T] :
    K.HasRightKanExtension T :=
  inferInstance

-- Lean proof of Corollary 10.15 (existence of left Kan extensions).
/-- Corollary 10.3.3, left Kan version. -/
theorem hasLeftKanExtension_of_pointwise
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseLeftKanExtension T] :
    K.HasLeftKanExtension T :=
  inferInstance

-- Lean proof of Corollary 10.10 (counit is an isomorphism).
/-- Corollary 10.3.4 (Mac Lane, X.3): if `K` is full and faithful, the counit
of a pointwise right Kan extension is an isomorphism. -/
theorem rightKanExtension_counit_iso_of_full_faithful
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.Full] [K.Faithful]
    [K.HasPointwiseRightKanExtension T] :
    IsIso (K.pointwiseRightKanExtensionCounit T) :=
  -- Take the isomorphism part of the pointwise right Kan extension.
  (pointwiseRightKanExtensionIsPointwiseRightKanExtension K T).isIso_hom

-- Lean proof of Corollary 10.11 (a Kan extension that extends T).
/-- Corollary 10.3.6 (Mac Lane, X.3): for a full and faithful `K`, a pointwise
right Kan extension of `T` along `K` gives a functor that extends `T` up to
natural isomorphism and is a right Kan extension with that isomorphism as
counit. -/
theorem rightKanExtension_iso_extension_of_full_faithful
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.Full] [K.Faithful]
    [K.HasPointwiseRightKanExtension T] :
    ∃ (R : C ⥤ A) (ε : K ⋙ R ⟶ T),
      IsIso ε ∧ R.IsRightKanExtension ε :=
  -- Use the pointwise extension, its counit, and the two results above.
  ⟨K.pointwiseRightKanExtension T,
    K.pointwiseRightKanExtensionCounit T,
    rightKanExtension_counit_iso_of_full_faithful K T,
    rightKanExtension_limit_formula K T⟩

-- Lean proof of Corollary 10.9 (the right adjoint).
/-- The right Kan extension functor `K.ran` is right adjoint to restriction
along `K` when every functor has a right Kan extension. -/
def kanExtension_ran_adjunction
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C)
    [∀ T : M ⥤ A, K.HasRightKanExtension T] :
    (whiskeringLeft M C A).obj K ⊣ K.ran (H := A) :=
  -- The library builds the adjunction from right Kan extensions.
  K.ranAdjunction A

-- Lean proof of Corollary 10.15 (the left adjoint).
/-- The left Kan extension functor `K.lan` is left adjoint to restriction
along `K` when every functor has a left Kan extension. -/
def kanExtension_lan_adjunction
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C)
    [∀ T : M ⥤ A, K.HasLeftKanExtension T] :
    K.lan (H := A) ⊣ (whiskeringLeft M C A).obj K :=
  -- The library builds the adjunction from left Kan extensions.
  K.lanAdjunction A

end KanExtension

/-! ## 4. Kan extensions as coends -/

section Coends

-- Lean proof of Proposition 10.13 (bijection for a left Kan extension).
/-- The bijection (10.3.9), `Nat(Lan_K T, S) ≅ Nat(T, S K)`, obtained from the
left Kan extension adjunction. -/
def leftKanExtension_homEquiv
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C)
    [∀ T : M ⥤ A, K.HasLeftKanExtension T]
    (T : M ⥤ A) (S : C ⥤ A) :
    (K.lan.obj T ⟶ S) ≃ (T ⟶ K ⋙ S) :=
  -- Evaluate the left Kan extension adjunction at `T` and `S`.
  (K.lanAdjunction A).homEquiv T S

-- Lean proof of Proposition 10.6 (bijection for a right Kan extension).
/-- The bijection (10.3.2), `Nat(S, Ran_K T) ≅ Nat(S K, T)`, obtained from the
right Kan extension adjunction. -/
def rightKanExtension_homEquiv
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C)
    [∀ T : M ⥤ A, K.HasRightKanExtension T]
    (S : C ⥤ A) (T : M ⥤ A) :
    (S ⟶ K.ran.obj T) ≃ (K ⋙ S ⟶ T) :=
  -- Take the inverse of the right Kan extension adjunction bijection.
  ((K.ranAdjunction A).homEquiv S T).symm

end Coends

/-! ## 5. Pointwise Kan extensions -/

section PointwiseKanExtensions

-- Lean definition: preservation of a right Kan extension (Definition 10.22).
/-- Definition 10.5.1 (Mac Lane, X.5): a functor `G` preserves a right Kan
extension when the image with the image counit is again a right Kan extension. -/
abbrev PreservesRightKanExtension
    {M C A X : Type*}
    [Category* M] [Category* C] [Category* A] [Category* X]
    (G : A ⥤ X) (T : M ⥤ A) (K : M ⥤ C) :
    Prop :=
  Functor.PreservesRightKanExtension G T K

-- Lean definition: pointwise right Kan extension (Definition 10.25).
/-- Definition 10.5.2 (Mac Lane, X.5): a right Kan extension is pointwise when
the limit over `(c ↓ K)` exists and gives its value at every `c`. -/
def IsPointwiseRightKanExtension
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A}
    (R : C ⥤ A) (ε : K ⋙ R ⟶ T) :
    Prop :=
  -- Package `R` and `ε` as a right extension and use the library notion.
  Nonempty (Functor.RightExtension.mk R ε).IsPointwiseRightKanExtension

-- Lean definition: pointwise left Kan extension (Definition 10.25).
/-- Definition 10.5.2, left Kan version: a left Kan extension is pointwise
when the colimit over `(K ↓ c)` exists and gives its value at every `c`. -/
def IsPointwiseLeftKanExtension
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A}
    (L : C ⥤ A) (η : T ⟶ K ⋙ L) :
    Prop :=
  -- Package `L` and `η` as a left extension and use the library notion.
  Nonempty (Functor.LeftExtension.mk L η).IsPointwiseLeftKanExtension

-- Lean proof of Theorem 10.23 (right adjoints preserve right Kan extensions).
/-- Theorem 10.5.3 (Mac Lane, X.5): a right adjoint preserves right Kan
extensions. -/
theorem rightAdjoint_preserves_rightKanExtension
    {M C A X : Type*}
    [Category* M] [Category* C] [Category* A] [Category* X]
    (G : A ⥤ X) [G.IsRightAdjoint]
    (T : M ⥤ A) (K : M ⥤ C) :
    Functor.PreservesRightKanExtension G T K :=
  -- The library supplies this instance for right adjoints.
  inferInstance

/-- Dual of the previous theorem: a left adjoint preserves left Kan extensions. -/
theorem leftAdjoint_preserves_leftKanExtension
    {M C A X : Type*}
    [Category* M] [Category* C] [Category* A] [Category* X]
    (F : A ⥤ X) [F.IsLeftAdjoint]
    (T : M ⥤ A) (K : M ⥤ C) :
    Functor.PreservesLeftKanExtension F T K :=
  -- The library supplies this instance for left adjoints.
  inferInstance

-- Lean proof of Theorem 10.26 (pointwise right Kan extensions).
/-- Theorem 10.5.4 (Mac Lane, X.5): `T` has a pointwise right Kan extension
along `K` if and only if the limit of `(c ↓ K) → M → A` exists for every `c`. -/
theorem pointwiseRightKanExtension_exists_iff
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A) :
    (∃ (R : C ⥤ A) (ε : K ⋙ R ⟶ T),
      IsPointwiseRightKanExtension R ε) ↔
      K.HasPointwiseRightKanExtension T := by
  constructor
  · -- A pointwise right Kan extension gives the pointwise limits.
    rintro ⟨R, ε, h⟩
    exact
      Functor.RightExtension.IsPointwiseRightKanExtension.hasPointwiseRightKanExtension
        h.some
  · -- Pointwise limits build a pointwise right Kan extension.
    intro h
    exact
      ⟨K.pointwiseRightKanExtension T,
        K.pointwiseRightKanExtensionCounit T,
        ⟨pointwiseRightKanExtensionIsPointwiseRightKanExtension K T⟩⟩

-- Lean proof of the left Kan version of Theorem 10.26 (pointwise left Kan extensions).
/-- Theorem 10.5.4, left Kan version: `T` has a pointwise left Kan extension
along `K` if and only if the colimit of `(K ↓ c) → M → A` exists for every `c`. -/
theorem pointwiseLeftKanExtension_exists_iff
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A) :
    (∃ (L : C ⥤ A) (η : T ⟶ K ⋙ L),
      IsPointwiseLeftKanExtension L η) ↔
      K.HasPointwiseLeftKanExtension T := by
  constructor
  · -- A pointwise left Kan extension gives the pointwise colimits.
    rintro ⟨L, η, h⟩
    exact
      Functor.LeftExtension.IsPointwiseLeftKanExtension.hasPointwiseLeftKanExtension
        h.some
  · -- Pointwise colimits build a pointwise left Kan extension.
    intro h
    exact
      ⟨K.pointwiseLeftKanExtension T,
        K.pointwiseLeftKanExtensionUnit T,
        ⟨pointwiseLeftKanExtensionIsPointwiseLeftKanExtension K T⟩⟩

end PointwiseKanExtensions

/-! ## 6. Density -/

section Density

-- Lean definition: dense functor (Definition 10.30).
/-- Definition 10.6.1 (Mac Lane, X.6): a functor `K` is dense when every object
of its target is the canonical colimit of the objects `K m`. -/
abbrev IsDense
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    Prop :=
  Functor.IsDense K

-- Lean definition: codense functor (Definition 10.32).
/-- Definition 10.6.1 (dual, Mac Lane, X.6): `K` is codense when `K.op` is
dense, equivalently when the canonical limit formula holds. -/
def IsCodense
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    Prop :=
  -- A functor is codense when its opposite is dense.
  Functor.IsDense K.op

/-- Density is equivalent to the identity functor being a pointwise left Kan
extension of `K` along itself. -/
theorem isDense_iff_pointwiseLeftKanExtension
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    IsDense K ↔
      Nonempty
        (Functor.LeftExtension.mk (𝟭 C)
          (Functor.rightUnitor K).inv).IsPointwiseLeftKanExtension :=
  -- The library states the pointwise left Kan criterion.
  Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension K

-- Lean proof of Proposition 10.33 (codensity as a pointwise right Kan extension).
/-- Proposition 10.6.2 (Mac Lane, X.6), in dual form: `K` is codense if and
only if the identity functor on the opposite category is a pointwise left Kan
extension of `K.op` along itself. -/
theorem codense_iff_pointwiseLeftKanExtension
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    IsCodense K ↔
      Nonempty
        (Functor.LeftExtension.mk (𝟭 Cᵒᵖ)
          (Functor.rightUnitor K.op).inv).IsPointwiseLeftKanExtension :=
  -- Apply the dense criterion to the opposite functor.
  Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension K.op

-- Lean proof of Proposition 10.34 (restricted Yoneda is full and faithful).
/-- Proposition 10.6.3 (Mac Lane, X.6): `K` is codense if and only if
`c ↦ C(c, K -)` is full and faithful on the opposite category. -/
theorem codense_iff_restrictedYoneda_fullyFaithful
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) [K.Full] :
    IsCodense K ↔ Nonempty (Presheaf.restrictedYoneda K.op).FullyFaithful :=
  -- Apply the dense criterion to the opposite functor.
  Functor.isDense_iff_fullyFaithful_restrictedYoneda (F := K.op)

-- Lean proof of Corollary 10.35 (the co-Yoneda embedding is dense).
/-- Corollary 10.6.4 (Mac Lane, X.6): the co-Yoneda embedding is dense, the
dual statement of the Yoneda embedding being codense. -/
theorem coyoneda_isDense
    {C : Type u} [Category.{v} C] :
    Functor.IsDense (coyoneda.{v} (C := C)) :=
  inferInstance

-- Lean proof of Corollary 10.35 (the Yoneda embedding is dense).
/-- The Yoneda embedding is dense. -/
theorem yoneda_isDense
    {C : Type u} [Category.{v} C] :
    Functor.IsDense (yoneda (C := C)) :=
  inferInstance

end Density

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
