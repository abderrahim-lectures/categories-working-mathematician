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

Each declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The definitions and main results of Mac Lane's Chapter IV are expressed
through Mathlib's adjunction API (`F ⊣ G`, `Adjunction.homEquiv`, units and
counits), with explicit proofs.
-/

namespace CategoriesBook.Ch4

universe u v

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits

noncomputable section

/-! ## Section 1. Adjunctions -/

/-- Definition (adjunction). An adjunction from `X` to `A` is a pair of
functors `F : X ⥤ A`, `G : A ⥤ X` with a natural bijection of hom-sets.
Mathlib's `Adjunction` structure records the unit, the counit and the
triangular identities. -/
abbrev adjunctionDef {X A : Type u} [Category.{v} X] [Category.{v} A]
    (F : X ⥤ A) (G : A ⥤ X) := F ⊣ G

/-- Theorem 1: the triangular identities for the unit and the counit. -/
theorem adjunction_unit_counit_identities {X A : Type u} [Category.{v} X]
    [Category.{v} A] {F : X ⥤ A} {G : A ⥤ X} (adj : F ⊣ G) (x : X) (a : A) :
    F.map (adj.unit.app x) ≫ adj.counit.app (F.obj x) = 𝟙 (F.obj x) ∧
      adj.unit.app (G.obj a) ≫ G.map (adj.counit.app a) = 𝟙 (G.obj a) :=
  ⟨adj.left_triangle_components x, adj.right_triangle_components a⟩

/-- Theorem 1, formula (4): the right adjunct of `f : F x ⟶ a` is
`G f ∘ η_x`. -/
theorem adjunction_rightAdjunct_eq_unit_comp {X A : Type u} [Category.{v} X]
    [Category.{v} A] {F : X ⥤ A} {G : A ⥤ X} (adj : F ⊣ G) {x : X} {a : A}
    (f : F.obj x ⟶ a) :
    adj.homEquiv x a f = adj.unit.app x ≫ G.map f :=
  Adjunction.homEquiv_unit adj x a f

/-- Theorem 1, formula (5): the left adjunct of `g : x ⟶ G a` is
`ε_a ∘ F g`. -/
theorem adjunction_leftAdjunct_eq_counit_comp {X A : Type u} [Category.{v} X]
    [Category.{v} A] {F : X ⥤ A} {G : A ⥤ X} (adj : F ⊣ G) {x : X} {a : A}
    (g : x ⟶ G.obj a) :
    (adj.homEquiv x a).symm g = F.map g ≫ adj.counit.app a :=
  Adjunction.homEquiv_counit adj x a g

/-- Theorem 2 (i): an adjunction is determined by its unit. -/
theorem adjunction_ext_unit {X A : Type u} [Category.{v} X] [Category.{v} A]
    {F : X ⥤ A} {G : A ⥤ X} {adj adj' : F ⊣ G}
    (h : adj.unit = adj'.unit) : adj = adj' :=
  Adjunction.ext h

/-- Corollary 1: any two left adjoints of the same functor are naturally
isomorphic. -/
def leftAdjoint_unique {X A : Type u} [Category.{v} X]
    [Category.{v} A] {F F' : X ⥤ A} {G : A ⥤ X}
    (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G) : F ≅ F' :=
  Adjunction.leftAdjointUniq adj₁ adj₂

/-- Theorem 3: the left adjoint of an additive functor is additive, and
the adjunction bijections are isomorphisms of abelian groups. -/
theorem additive_left_adjoint {A M : Type u} [Category.{v} A] [Category.{v} M]
    [Preadditive A] [Preadditive M] {F : M ⥤ A} {G : A ⥤ M}
    (adj : F ⊣ G) [G.Additive] :
    F.Additive ∧ ∀ (m : M) (a : A) (f f' : F.obj m ⟶ a),
      adj.homEquiv m a (f + f') = adj.homEquiv m a f + adj.homEquiv m a f' := by
  haveI : F.Additive := Adjunction.left_adjoint_additive adj
  exact ⟨inferInstance, fun m a f f' => adj.homAddEquiv_add m a f f'⟩

/-! ## Section 2. Examples of adjoints -/

/-- The free-forgetful adjunction for `R`-modules. -/
def freeModuleAdjunction (R : Type u) [Ring R] :
    ModuleCat.free R ⊣ forget (ModuleCat.{u} R) :=
  ModuleCat.adj R

/-- The currying bijection `hom(S × T, R) ≅ hom(S, hom(T, R))` in `Set`. -/
def setCurryEquiv (S T R : Type u) : (S × T → R) ≃ (S → T → R) where
  toFun f s t := f (s, t)
  invFun g p := g p.1 p.2
  left_inv f := by
    funext p
    cases p with
    | mk s t => rfl
  right_inv g := rfl

/-! ## Section 3. Reflective subcategories -/

/-- Definition: a functor `K : A ⥤ B` is a reflection when it has a left
adjoint. For a full subcategory inclusion `K`, this is a reflective
subcategory. -/
def IsReflection {A B : Type u} [Category.{v} A] [Category.{v} B]
    (K : A ⥤ B) : Prop :=
  ∃ F : B ⥤ A, Nonempty (F ⊣ K)

/-- Theorem 1 (i): the right adjoint `G` is faithful exactly when every
component of the counit is an epimorphism. -/
theorem faithful_iff_counit_epi {X A : Type u} [Category.{v} X]
    [Category.{v} A] {F : X ⥤ A} {G : A ⥤ X} (adj : F ⊣ G) :
    G.Faithful ↔ ∀ a : A, Epi (adj.counit.app a) :=
  ⟨fun h => by
      have hG : G.Faithful := h
      intro a
      exact @Adjunction.counit_epi_of_R_faithful _ _ _ _ _ _ adj hG a,
   fun h => Adjunction.faithful_R_of_epi_counit_app adj⟩

/-- Theorem 1 (ii): the right adjoint `G` is full exactly when every
component of the counit is a split monomorphism. -/
theorem full_iff_counit_splitMono {X A : Type u} [Category.{v} X]
    [Category.{v} A] {F : X ⥤ A} {G : A ⥤ X} (adj : F ⊣ G) :
    G.Full ↔ ∀ a : A, IsSplitMono (adj.counit.app a) :=
  ⟨fun h => by
      have hG : G.Full := h
      intro a
      exact @Adjunction.counit_isSplitMono_of_R_full _ _ _ _ _ _ adj hG a,
   fun h => Adjunction.full_R_of_isSplitMono_counit_app adj⟩

/-- Theorem 1 (consequence): `G` is full and faithful exactly when every
component of the counit is an isomorphism. -/
theorem fullyFaithful_iff_counit_isIso {X A : Type u} [Category.{v} X]
    [Category.{v} A] {F : X ⥤ A} {G : A ⥤ X} (adj : F ⊣ G) :
    (G.Full ∧ G.Faithful) ↔ ∀ a : A, IsIso (adj.counit.app a) := by
  constructor
  · rintro ⟨hFull, hFaith⟩
    haveI : G.Full := hFull
    haveI : G.Faithful := hFaith
    intro a
    exact inferInstance
  · intro h
    constructor
    · exact Adjunction.full_R_of_isSplitMono_counit_app adj
    · exact Adjunction.faithful_R_of_epi_counit_app adj

/-! ## Section 4. Equivalence of categories -/

/-- Definition: `S : A ⥤ C` is an equivalence of categories when there is a
functor `T : C ⥤ A` with natural isomorphisms `S ⋙ T ≅ 𝟭 A` and
`T ⋙ S ≅ 𝟭 C`. -/
def IsEquivalenceOfCategories {A C : Type u} [Category.{v} A]
    [Category.{v} C] (S : A ⥤ C) : Prop :=
  ∃ T : C ⥤ A, Nonempty (S ⋙ T ≅ 𝟭 A) ∧ Nonempty (T ⋙ S ≅ 𝟭 C)

/-- Definition: `F` and `G` form an adjoint equivalence when they are
adjoint and the unit and counit are isomorphisms. -/
def IsAdjointEquivalence {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (G : D ⥤ C) : Prop :=
  ∃ adj : F ⊣ G, (∀ X : C, IsIso (adj.unit.app X)) ∧
    (∀ Y : D, IsIso (adj.counit.app Y))

/-- Theorem 1, (i) ⇔ (ii): `S` is an equivalence exactly when it is part of
an adjoint equivalence. -/
theorem equivalence_iff_adjointEquivalence {A C : Type u} [Category.{v} A]
    [Category.{v} C] (S : A ⥤ C) :
    IsEquivalenceOfCategories S ↔
      ∃ T : C ⥤ A, IsAdjointEquivalence T S := by
  constructor
  · rintro ⟨T, ⟨η⟩, ⟨ε⟩⟩
    let e : A ≌ C := CategoryTheory.Equivalence.mk S T η.symm ε
    refine ⟨e.inverse, e.symm.toAdjunction, ?_, ?_⟩
    · intro X
      exact inferInstance
    · intro Y
      exact inferInstance
  · rintro ⟨T, adj, hu, hc⟩
    refine ⟨T, ⟨?_, ?_⟩⟩
    · exact ⟨NatIso.ofComponents (fun Y => asIso (adj.counit.app Y))⟩
    · exact ⟨(NatIso.ofComponents (fun X => asIso (adj.unit.app X))).symm⟩

/-- Theorem 1, (i) ⇔ (iii): `S` is an equivalence exactly when it is full,
faithful and essentially surjective. -/
theorem equivalence_iff_full_faithful_essSurj {A C : Type u}
    [Category.{v} A] [Category.{v} C] (S : A ⥤ C) :
    IsEquivalenceOfCategories S ↔ S.Full ∧ S.Faithful ∧ S.EssSurj := by
  constructor
  · rintro ⟨T, ⟨η⟩, ⟨ε⟩⟩
    let e : A ≌ C := CategoryTheory.Equivalence.mk S T η.symm ε
    exact ⟨e.full_functor, e.faithful_functor, e.essSurj_functor⟩
  · rintro ⟨hFull, hFaithful, hEss⟩
    have hF : S.Full := hFull
    have hT : S.Faithful := hFaithful
    have hE : S.EssSurj := hEss
    have hEq : S.IsEquivalence := ⟨hT, hF, hE⟩
    let e : A ≌ C := S.asEquivalence
    exact ⟨e.inverse, ⟨e.unitIso.symm⟩, ⟨e.counitIso⟩⟩

/-! ## Section 5. Adjoints for preorders -/

/-- Definition: a Galois connection from `P` to `Q` is a pair of
order-reversing maps `L : P → Q` and `R : Q → P` with `q ≤ L p ↔ p ≤ R q`. -/
def GaloisConnectionDef {P Q : Type u} [Preorder P] [Preorder Q]
    (L : P → Q) (R : Q → P) : Prop :=
  ∀ p q, q ≤ L p ↔ p ≤ R q

/-- Theorem 1: `L : P ⥤ Qᵒᵖ` is left adjoint to `R : Qᵒᵖ ⥤ P` exactly when
the underlying maps form a Galois connection. -/
theorem galoisConnection_iff_adjunction {P Q : Type u} [Preorder P] [Preorder Q]
    (L : P ⥤ Qᵒᵖ) (R : Qᵒᵖ ⥤ P) :
    Nonempty (L ⊣ R) ↔
      GaloisConnectionDef (fun p => (L.obj p).unop)
        (fun q => R.obj (Opposite.op q)) := by
  constructor
  · rintro ⟨adj⟩ p q
    constructor
    · intro h
      have h' : L.obj p ⟶ Opposite.op q := (CategoryTheory.homOfLE h).op
      have h2 : p ⟶ R.obj (Opposite.op q) := (adj.homEquiv p (Opposite.op q)) h'
      exact CategoryTheory.leOfHom h2
    · intro h
      have h' : p ⟶ R.obj (Opposite.op q) := CategoryTheory.homOfLE h
      have h2 : L.obj p ⟶ Opposite.op q :=
        (adj.homEquiv p (Opposite.op q)).symm h'
      exact CategoryTheory.leOfHom h2.unop
  · intro h
    refine ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun p q =>
          { toFun := fun f =>
              CategoryTheory.homOfLE ((h p q.unop).mp (CategoryTheory.leOfHom f.unop))
            invFun := fun g =>
              (CategoryTheory.homOfLE ((h p q.unop).mpr
                (CategoryTheory.leOfHom g))).op
            left_inv := fun f => Subsingleton.elim _ _
            right_inv := fun g => Subsingleton.elim _ _ }
        homEquiv_naturality_left_symm := fun f g => Subsingleton.elim _ _
        homEquiv_naturality_right := fun f g => Subsingleton.elim _ _ }⟩

/-- The direct image functor `f_* : P(U) → P(V)` and the inverse image
functor `f^* : P(V) → P(U)` on the power-set preorders. -/
def directImageFunctor {U V : Type u} (f : U → V) : Set U ⥤ Set V :=
  Monotone.functor (f := fun X : Set U => f '' X)
    (fun _ _ h => Set.image_mono (f := f) h)

def inverseImageFunctor {U V : Type u} (f : U → V) : Set V ⥤ Set U :=
  Monotone.functor (f := fun Y : Set V => f ⁻¹' Y)
    (fun _ _ h => Set.preimage_mono (f := f) h)

/-- The direct image functor `f_* : P(U) → P(V)` is left adjoint to the
inverse image functor `f^* : P(V) → P(U)`. -/
theorem directImage_adjunction {U V : Type u} (f : U → V) :
    Nonempty (directImageFunctor f ⊣ inverseImageFunctor f) := by
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun h => CategoryTheory.homOfLE
            (Set.image_subset_iff.mp (CategoryTheory.leOfHom h))
          invFun := fun h => CategoryTheory.homOfLE
            (Set.image_subset_iff.mpr (CategoryTheory.leOfHom h))
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }⟩

/-! ## Section 6. Cartesian closed categories -/

/-- Definition: a cartesian closed category is a category with chosen finite
products in which every functor `- × b` has a right adjoint. Mathlib records
this as `CartesianMonoidalCategory` together with `MonoidalClosed`. -/
class IsCartesianClosed (C : Type u) [Category.{v} C]
    extends CartesianMonoidalCategory C, MonoidalClosed C

/-- Example: the category of sets is cartesian closed. -/
instance typesCartesianClosed : IsCartesianClosed (Type u) where

/-- Example: for a set `B`, the functor `B × -` is left adjoint to
`c ↦ hom(B, c)`; this is the exponential `c^B` in `Set`. -/
def typesCurryAdjunction (B : Type u) :
    MonoidalCategory.tensorLeft B ⊣ coyoneda.obj (Opposite.op B) :=
  Types.tensorProductAdjunction B

/-! ## Section 7. Transformations of adjoints -/

/-- Definition: the conjugate of `σ : F ⟶ F'` for adjunctions `F ⊣ G` and
`F' ⊣ G'` is a natural transformation `G' ⟶ G`. Mathlib's
`conjugateEquiv` makes this a bijection. -/
def conjugatePair {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F F' : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G') :
    (F ⟶ F') ≃ (G' ⟶ G) :=
  CategoryTheory.conjugateEquiv adj' adj

/-- Theorem 2, diagram (5): a conjugate pair satisfies the commutativity of
the hom-set square. -/
theorem conjugatePair_homEquiv {C D : Type u} [Category.{v} C]
    [Category.{v} D] {F F' : C ⥤ D} {G G' : D ⥤ C}
    (adj : F ⊣ G) (adj' : F' ⊣ G') (σ : F ⟶ F') {x : C} {a : D}
    (f : F'.obj x ⟶ a) :
    adj'.homEquiv x a f ≫ (conjugatePair adj adj' σ).app a =
      adj.homEquiv x a (σ.app x ≫ f) := by
  calc
    adj'.homEquiv x a f ≫ (conjugatePair adj adj' σ).app a
        = (adj'.unit.app x ≫ G'.map f) ≫ (conjugatePair adj adj' σ).app a := by
          rw [Adjunction.homEquiv_unit adj' x a f]
    _ = adj'.unit.app x ≫ (G'.map f ≫ (conjugatePair adj adj' σ).app a) := by
          rw [Category.assoc]
    _ = adj'.unit.app x ≫ ((conjugatePair adj adj' σ).app (F'.obj x) ≫ G.map f) := by
          rw [← NatTrans.naturality (conjugatePair adj adj' σ) f]
    _ = (adj'.unit.app x ≫ (conjugatePair adj adj' σ).app (F'.obj x)) ≫ G.map f := by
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

/-- Definition: an adjunction with a parameter `F ⊣₂ G` consists of
adjunctions `F.obj p ⊣ G.obj (op p)` natural in `p`. -/
abbrev parametrizedAdjunctionDef {C₁ C₂ C₃ : Type u}
    [Category.{v} C₁] [Category.{v} C₂] [Category.{v} C₃]
    (F : C₁ ⥤ C₂ ⥤ C₃) (G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂) := F ⊣₂ G

/-- Theorem 3: naturality of the adjunction with a parameter in the
parameter. -/
theorem parametrized_homEquiv_naturality_one {C₁ C₂ C₃ : Type u}
    [Category.{v} C₁] [Category.{v} C₂] [Category.{v} C₃]
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adj : F ⊣₂ G)
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) {X₂ : C₂} {X₃ : C₃}
    (g : (F.obj Y₁).obj X₂ ⟶ X₃) :
    adj.homEquiv ((F.map f₁).app X₂ ≫ g) =
      adj.homEquiv g ≫ (G.map f₁.op).app X₃ :=
  adj.homEquiv_naturality_one f₁ g

/-- Theorem 3: naturality of the adjunction with a parameter in the source
variable. -/
theorem parametrized_homEquiv_naturality_two {C₁ C₂ C₃ : Type u}
    [Category.{v} C₁] [Category.{v} C₂] [Category.{v} C₃]
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adj : F ⊣₂ G)
    {X₁ : C₁} {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) {X₃ : C₃}
    (g : (F.obj X₁).obj Y₂ ⟶ X₃) :
    adj.homEquiv ((F.obj X₁).map f₂ ≫ g) = f₂ ≫ adj.homEquiv g :=
  adj.homEquiv_naturality_two f₂ g

/-- Theorem 3: naturality of the adjunction with a parameter in the target
variable. -/
theorem parametrized_homEquiv_naturality_three {C₁ C₂ C₃ : Type u}
    [Category.{v} C₁] [Category.{v} C₂] [Category.{v} C₃]
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adj : F ⊣₂ G)
    {X₁ : C₁} {X₂ : C₂} {X₃ Y₃ : C₃} (f₃ : X₃ ⟶ Y₃)
    (g : (F.obj X₁).obj X₂ ⟶ X₃) :
    adj.homEquiv (g ≫ f₃) = adj.homEquiv g ≫ (G.obj (Opposite.op X₁)).map f₃ :=
  adj.homEquiv_naturality_three f₃ g

/-! ## Section 8. Composition of adjoints -/

/-- Theorem 1: composition of two adjunctions. -/
def compAdjunction {C D E : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) : F ⋙ H ⊣ I ⋙ G :=
  adj₁.comp adj₂

/-- Theorem 1: the unit of the composite adjunction is `G η̄ F · η`. -/
theorem compAdjunction_unit {C D E : Type u} [Category.{v} C]
    [Category.{v} D] [Category.{v} E] {F : C ⥤ D} {G : D ⥤ C}
    {H : D ⥤ E} {I : E ⥤ D} (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (X : C) :
    (compAdjunction adj₁ adj₂).unit.app X =
      adj₁.unit.app X ≫ G.map (adj₂.unit.app (F.obj X)) :=
  Adjunction.comp_unit_app adj₁ adj₂ X

/-- Theorem 1: the counit of the composite adjunction is `ε̄ · F̄ ε Ḡ`. -/
theorem compAdjunction_counit {C D E : Type u} [Category.{v} C]
    [Category.{v} D] [Category.{v} E] {F : C ⥤ D} {G : D ⥤ C}
    {H : D ⥤ E} {I : E ⥤ D} (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (Y : E) :
    (compAdjunction adj₁ adj₂).counit.app Y =
      H.map (adj₁.counit.app (I.obj Y)) ≫ adj₂.counit.app Y :=
  Adjunction.comp_counit_app adj₁ adj₂ Y

/-- Theorem 2: horizontal composition of conjugate pairs. -/
theorem conjugate_hcomp {X A D : Type u} [Category.{v} X] [Category.{v} A]
    [Category.{v} D] {F F' : X ⥤ A} {G G' : A ⥤ X}
    {Fb Fb' : A ⥤ D} {Gb Gb' : D ⥤ A}
    (adj₁ : F ⊣ G) (adj₁' : F' ⊣ G')
    (adj₂ : Fb ⊣ Gb) (adj₂' : Fb' ⊣ Gb')
    (σ : F ⟶ F') (σb : Fb ⟶ Fb') :
    conjugatePair (adj₁.comp adj₂) (adj₁'.comp adj₂') (σ ◫ σb) =
      conjugatePair adj₂ adj₂' σb ◫ conjugatePair adj₁ adj₁' σ := by
  dsimp [conjugatePair]
  rw [NatTrans.hcomp_eq_whiskerLeft_comp_whiskerRight σ σb]
  rw [← CategoryTheory.conjugateEquiv_comp (adj₁'.comp adj₂') (adj₁.comp adj₂')
        (adj₁.comp adj₂) (whiskerRight σ Fb') (whiskerLeft F σb)]
  rw [CategoryTheory.conjugateEquiv_whiskerRight adj₁' adj₁ adj₂' σ]
  rw [CategoryTheory.conjugateEquiv_whiskerLeft adj₂' adj₂ adj₁ σb]
  rw [NatTrans.hcomp_eq_whiskerLeft_comp_whiskerRight]

/-! ## Section 9. Subsets and characteristic functions -/

/-- Definition: the characteristic function of a subset `S ⊆ X`, valued in
`Bool`. It takes `true` on `S` and `false` outside `S`. -/
def characteristicFunction {X : Type u} (S : Set X) (x : X) : Bool := by
  classical
  exact if x ∈ S then true else false

/-- The characteristic function takes the value `true` exactly on `S`. -/
theorem characteristicFunction_eq_true_iff {X : Type u} (S : Set X) (x : X) :
    characteristicFunction S x = true ↔ x ∈ S := by
  classical
  unfold characteristicFunction
  by_cases h : x ∈ S
  · rw [ite_eq_left h]
    constructor
    · intro _
      exact h
    · intro _
      rfl
  · rw [ite_eq_right h]
    constructor
    · intro htrue
      cases htrue
    · intro hmem
      exact absurd hmem h

/-- Definition: a monomorphism `t : T ⟶ Ω` is a subobject classifier when
every monomorphism `m : U ⟶ X` is a pullback of `t` in a unique way. -/
def subobjectClassifierDef {C : Type u} [Category.{v} C]
    (T Ω : C) (ht : IsTerminal T) (t : T ⟶ Ω) : Prop :=
  Mono t ∧ ∀ {U X : C} (m : U ⟶ X) [Mono m],
    ∃! (χ : X ⟶ Ω), IsPullback m (ht.from U) χ t

/-! ## Section 10. Categories like sets -/

/-- Definition: an elementary topos is a category with finite limits and a
subobject classifier, and which is cartesian closed. The cartesian closed
structure is recorded by the two typeclass assumptions. -/
def elementaryToposDef (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] : Prop :=
  CategoryTheory.Limits.HasFiniteLimits C ∧ HasSubobjectClassifier C

end

end CategoriesBook.Ch4
