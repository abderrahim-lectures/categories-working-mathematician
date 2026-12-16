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

This file contains Lean declarations for Chapter III, "Universals and Limits".
Each declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace CategoriesBook.Ch3

universe u v

/-! ## 1. Universal arrows -/

section UniversalArrows

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

-- Lean definition: universal arrow from an object to a functor.
/-- A universal arrow from `c` to the functor `S`.
For each `f : c ⟶ S.obj d`, there is a unique `f' : r ⟶ d`
with `u ≫ S.map f' = f`. -/
def IsUniversalArrowFrom
    (S : D ⥤ C) (c : C) (r : D)
    (u : c ⟶ S.obj r) :
    Prop :=
  -- The unique factor of every arrow out of `c`.
  ∀ {d : D} (f : c ⟶ S.obj d), ∃! f' : r ⟶ d, u ≫ S.map f' = f

-- Lean definition: universal arrow from an object to a functor.
/-- A universal arrow from `c` to `S`, with its unique factorization data. -/
structure UniversalArrowFrom (S : D ⥤ C) (c : C) where
  -- The object `r` of `D`.
  r : D
  -- The universal arrow `u : c ⟶ S.obj r`.
  u : c ⟶ S.obj r
  -- The unique factor `r ⟶ d` of an arrow `c ⟶ S.obj d`.
  factor : ∀ {d : D}, (c ⟶ S.obj d) → (r ⟶ d)
  -- The factor turns `u` into the given arrow.
  factor_comp :
    ∀ {d : D} (f : c ⟶ S.obj d), u ≫ S.map (factor f) = f
  -- The factor is the only arrow with this property.
  factor_unique :
    ∀ {d : D} (f : c ⟶ S.obj d) (f' : r ⟶ d),
      u ≫ S.map f' = f → f' = factor f

/-- The explicit data of a universal arrow satisfies the universal property. -/
theorem universalArrowFrom_isUniversal
    {S : D ⥤ C} {c : C}
    (ua : UniversalArrowFrom S c) :
    IsUniversalArrowFrom S c ua.r ua.u := by
  intro d f
  -- `ua.factor f` is the required factor.
  refine ⟨ua.factor f, ua.factor_comp f, ?_⟩
  intro f' hf
  -- Uniqueness comes from the structure field.
  exact ua.factor_unique f f' hf

/-- Build a universal arrow from its universal property, using choice. -/
def universalArrowFromOfIsUniversal
    {S : D ⥤ C} {c : C} {r : D}
    {u : c ⟶ S.obj r}
    (h : IsUniversalArrowFrom S c r u) :
    UniversalArrowFrom S c where
  r := r
  u := u
  -- Choose the unique factor of each arrow.
  factor f := Classical.choose (h f)
  -- The chosen factor satisfies the equation.
  factor_comp f := (Classical.choose_spec (h f)).1
  -- It is the only such factor.
  factor_unique f f' hf := (Classical.choose_spec (h f)).2 f' hf

-- Lean definition: universal arrow from a functor to an object.
/-- The dual notion: a universal arrow from the functor `S` to `c`. -/
structure UniversalArrowTo (S : D ⥤ C) (c : C) where
  -- The object `r` of `D`.
  r : D
  -- The universal arrow `v : S.obj r ⟶ c`.
  v : S.obj r ⟶ c
  -- The unique factor `d ⟶ r` of an arrow `S.obj d ⟶ c`.
  factor : ∀ {d : D}, (S.obj d ⟶ c) → (d ⟶ r)
  -- The factor turns `v` into the given arrow.
  factor_comp :
    ∀ {d : D} (f : S.obj d ⟶ c), S.map (factor f) ≫ v = f
  -- The factor is the only arrow with this property.
  factor_unique :
    ∀ {d : D} (f : S.obj d ⟶ c) (f' : d ⟶ r),
      S.map f' ≫ v = f → f' = factor f

-- Lean definition: universal element.
/-- A universal element for a functor `H : D ⥤ Type v`. -/
structure UniversalElement (H : D ⥤ Type v) where
  -- The representing object `r`.
  r : D
  -- The universal element `e : H.obj r`.
  e : H.obj r
  -- The unique factor `r ⟶ d` of an element of `H.obj d`.
  factor : ∀ {d : D}, H.obj d → (r ⟶ d)
  -- The factor maps `e` to the given element.
  factor_eq : ∀ {d : D} (x : H.obj d), H.map (factor x) e = x
  -- The factor is the only arrow with this property.
  factor_unique :
    ∀ {d : D} (x : H.obj d) (f : r ⟶ d),
      H.map f e = x → f = factor x

-- Lean proof of the uniqueness of universal arrows.
/-- Two universal arrows from `c` to `S` are isomorphic in a unique way. -/
theorem universalArrowFrom_unique
    {S : D ⥤ C} {c : C}
    (ua₁ ua₂ : UniversalArrowFrom S c) :
    ∃! e : ua₁.r ≅ ua₂.r,
      ua₁.u ≫ S.map e.hom = ua₂.u := by
  -- Each universal arrow is its own factor for `u`.
  have hself₁ : ua₁.factor ua₁.u = 𝟙 ua₁.r := by
    have h : ua₁.u ≫ S.map (𝟙 ua₁.r) = ua₁.u := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (ua₁.factor_unique ua₁.u (𝟙 ua₁.r) h).symm
  have hself₂ : ua₂.factor ua₂.u = 𝟙 ua₂.r := by
    have h : ua₂.u ≫ S.map (𝟙 ua₂.r) = ua₂.u := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (ua₂.factor_unique ua₂.u (𝟙 ua₂.r) h).symm
  -- The factors in both directions are inverse to each other.
  have hcomp₁ : ua₁.factor ua₂.u ≫ ua₂.factor ua₁.u = 𝟙 ua₁.r := by
    have h :
        ua₁.u ≫ S.map (ua₁.factor ua₂.u ≫ ua₂.factor ua₁.u) =
          ua₁.u := by
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
        ua₁.factor_comp ua₂.u, ua₂.factor_comp ua₁.u]
    calc ua₁.factor ua₂.u ≫ ua₂.factor ua₁.u
        = ua₁.factor ua₁.u := ua₁.factor_unique ua₁.u _ h
      _ = 𝟙 ua₁.r := hself₁
  have hcomp₂ : ua₂.factor ua₁.u ≫ ua₁.factor ua₂.u = 𝟙 ua₂.r := by
    have h :
        ua₂.u ≫ S.map (ua₂.factor ua₁.u ≫ ua₁.factor ua₂.u) =
          ua₂.u := by
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
        ua₂.factor_comp ua₁.u, ua₁.factor_comp ua₂.u]
    calc ua₂.factor ua₁.u ≫ ua₁.factor ua₂.u
        = ua₂.factor ua₂.u := ua₂.factor_unique ua₂.u _ h
      _ = 𝟙 ua₂.r := hself₂
  -- Build the isomorphism from the two inverse factors.
  refine ⟨⟨ua₁.factor ua₂.u, ua₂.factor ua₁.u, hcomp₁, hcomp₂⟩,
    ua₁.factor_comp ua₂.u, ?_⟩
  intro e he
  -- Uniqueness of the isomorphism follows from uniqueness of the factor.
  apply Iso.ext
  exact ua₁.factor_unique ua₂.u e.hom he

end UniversalArrows

/-! ## 2. The Yoneda lemma -/

section Yoneda

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

-- Lean proof of universal arrows as natural bijections.
/-- The functor `d ↦ C(c, S d)` associated with a functor `S : D ⥤ C`. -/
abbrev homFunctorOf (S : D ⥤ C) (c : C) : D ⥤ Type v :=
  S ⋙ coyoneda.obj (op c)

/-- The map of `homFunctorOf S c` on an arrow applies `S.map` on the right. -/
lemma homFunctorOf_map_app
    (S : D ⥤ C) (c : C) {d d' : D} (f : d ⟶ d')
    (g : c ⟶ S.obj d) :
    (homFunctorOf S c).map f g = g ≫ S.map f :=
  rfl

/-- A universal arrow from `c` to `S` gives a representation of
`d ↦ C(c, S d)` by `ua.r`. -/
def universalArrowFromCorepresentableBy
    {S : D ⥤ C} {c : C}
    (ua : UniversalArrowFrom S c) :
    (homFunctorOf S c).CorepresentableBy ua.r where
  homEquiv {d} :=
    { toFun := fun f' => ua.u ≫ S.map f'
      invFun := fun f => ua.factor f
      left_inv := fun f' =>
        (ua.factor_unique (ua.u ≫ S.map f') f' rfl).symm
      right_inv := fun f => ua.factor_comp f }
  homEquiv_comp {Y Y'} g f := by
    -- Unfold the map in the target functor.
    show ua.u ≫ S.map (f ≫ g) =
      (ConcreteCategory.hom ((homFunctorOf S c).map g))
        (ua.u ≫ S.map f)
    rw [homFunctorOf_map_app, CategoryTheory.Functor.map_comp]
    -- Both sides are `(ua.u ≫ S.map f) ≫ S.map g`.
    exact (Category.assoc ua.u (S.map f) (S.map g)).symm

/-- A representation of `d ↦ C(c, S d)` by `r` gives a universal arrow
from `c` to `S` with object `r`. -/
def universalArrowFromOfCorepresentableBy
    {S : D ⥤ C} {c : C} {r : D}
    (ρ : (homFunctorOf S c).CorepresentableBy r) :
    UniversalArrowFrom S c where
  r := r
  u := ρ.homEquiv (𝟙 r)
  factor {d} f := ρ.homEquiv.symm f
  factor_comp {d} f := by
    -- Naturality of `ρ.homEquiv` on `f` and `𝟙 r`.
    have h := ρ.homEquiv_comp (Y := r) (Y' := d)
      (ρ.homEquiv.symm f) (𝟙 r)
    rw [Category.id_comp, Equiv.apply_symm_apply] at h
    rw [homFunctorOf_map_app] at h
    exact h.symm
  factor_unique {d} f f' hf := by
    -- Naturality of `ρ.homEquiv` on `f'` and `𝟙 r`.
    have h := ρ.homEquiv_comp (Y := r) (Y' := d) f' (𝟙 r)
    rw [Category.id_comp] at h
    rw [homFunctorOf_map_app] at h
    -- The two arrows have the same image under `ρ.homEquiv`.
    have h' : ρ.homEquiv f' = ρ.homEquiv (ρ.homEquiv.symm f) := by
      rw [h, hf]
      exact (ρ.homEquiv.apply_symm_apply f).symm
    exact ρ.homEquiv.injective h'

-- Lean proof of universal arrows as natural bijections.
/-- A universal arrow with object `r` exists if and only if `d ↦ C(c, S d)`
is representable by `r`. -/
theorem universalArrowFrom_iff_corepresentableBy
    (S : D ⥤ C) (c : C) (r : D) :
    (∃ u : c ⟶ S.obj r, IsUniversalArrowFrom S c r u) ↔
      Nonempty ((homFunctorOf S c).CorepresentableBy r) := by
  constructor
  · rintro ⟨u, h⟩
    -- Turn the universal property into a representation.
    let ua : UniversalArrowFrom S c := universalArrowFromOfIsUniversal h
    exact ⟨universalArrowFromCorepresentableBy ua⟩
  · rintro ⟨ρ⟩
    -- Turn the representation into a universal arrow.
    let ua : UniversalArrowFrom S c :=
      universalArrowFromOfCorepresentableBy ρ
    exact ⟨ua.u, universalArrowFrom_isUniversal ua⟩

-- Lean proof of universal arrows as natural bijections.
/-- Universal arrows from `c` to `S` with object `r` correspond bijectively
to corepresentations of `d ↦ C(c, S d)` by `r`. -/
def universalArrowFromEquivCorepresentableBy
    (S : D ⥤ C) (c : C) (r : D) :
    {u : c ⟶ S.obj r // IsUniversalArrowFrom S c r u} ≃
      (homFunctorOf S c).CorepresentableBy r :=
  { toFun := fun u =>
      universalArrowFromCorepresentableBy (universalArrowFromOfIsUniversal u.2)
    invFun := fun ρ =>
      ⟨ρ.homEquiv (𝟙 r),
        universalArrowFrom_isUniversal
          (universalArrowFromOfCorepresentableBy ρ)⟩
    left_inv := by
      -- Equality of subtypes reduces to equality of the arrows.
      rintro ⟨u, hu⟩
      apply Subtype.ext
      simp [universalArrowFromOfIsUniversal, universalArrowFromCorepresentableBy]
    right_inv := by
      intro ρ
      -- Extensionality of `CorepresentableBy` reduces to one equation.
      apply Functor.CorepresentableBy.ext
      show ρ.homEquiv (𝟙 r) ≫ S.map (𝟙 r) = ρ.homEquiv (𝟙 r)
      rw [S.map_id, Category.comp_id] }

-- Lean definition: representation of a functor.
/-- A representation of a functor `K : D ⥤ Set` by an object `r`. -/
structure Representation (K : D ⥤ Type v) where
  -- The representing object `r`.
  r : D
  -- The isomorphism `D(r, -) ≅ K`.
  ψ : coyoneda.obj (op r) ≅ K

-- Lean definition: representation of a functor.
/-- Representations by `r` are the same as corepresentations by `r`. -/
def representationEquivCorepresentableBy
    (K : D ⥤ Type v) (r : D) :
    (coyoneda.obj (op r) ≅ K) ≃ K.CorepresentableBy r :=
  (Functor.corepresentableByEquiv (F := K) (X := r)).symm

/-- A universal element of `K` gives a corepresentation of `K` by its
object `r`. -/
def UniversalElement.toCorepresentableBy
    {K : D ⥤ Type v}
    (ue : UniversalElement K) :
    K.CorepresentableBy ue.r where
  homEquiv {d} :=
    { toFun := fun f => K.map f ue.e
      invFun := ue.factor
      left_inv := fun f => (ue.factor_unique (K.map f ue.e) f rfl).symm
      right_inv := fun x => ue.factor_eq x }
  homEquiv_comp {Y Y'} g f := by
    -- Compare the two sides of naturality.
    change K.map (f ≫ g) ue.e = K.map g (K.map f ue.e)
    rw [CategoryTheory.Functor.map_comp]
    exact rfl

/-- A universal element of `K` gives a representation of `K`. -/
def UniversalElement.toRepresentation
    {K : D ⥤ Type v}
    (ue : UniversalElement K) :
    Representation K where
  r := ue.r
  ψ := Functor.corepresentableByEquiv (F := K) (X := ue.r)
    ue.toCorepresentableBy

/-- A representation of `K` gives a universal element of `K`. -/
def representationToUniversalElement
    {K : D ⥤ Type v}
    (R : Representation K) :
    UniversalElement K := by
  let ρ : K.CorepresentableBy R.r :=
    representationEquivCorepresentableBy K R.r R.ψ
  refine
    { r := R.r
      e := ρ.homEquiv (𝟙 R.r)
      factor := fun {d} x => ρ.homEquiv.symm x
      factor_eq := ?_
      factor_unique := ?_ }
  · intro d x
    -- `ρ.homEquiv` takes its inverse back to `x`.
    have h := ρ.homEquiv_eq (f := ρ.homEquiv.symm x)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · intro d x f hf
    -- Two elements with the same image under `ρ.homEquiv` are equal.
    have hx := ρ.homEquiv_eq (f := f)
    rw [hf] at hx
    exact ρ.homEquiv.injective
      ((hx.trans (ρ.homEquiv.apply_symm_apply x).symm))

-- Lean proof: representations and universal elements correspond.
/-- Universal elements of `K` exist if and only if representations of `K`
exist. -/
theorem universalElement_iff_representation
    {K : D ⥤ Type v} :
    Nonempty (UniversalElement K) ↔ Nonempty (Representation K) := by
  constructor
  · rintro ⟨ue⟩
    exact ⟨ue.toRepresentation⟩
  · rintro ⟨R⟩
    exact ⟨representationToUniversalElement R⟩

/-- Going through `UniversalElement` and `Representation` recovers the
same corepresentation. -/
lemma toCorepresentableBy_representationToUniversalElement
    {K : D ⥤ Type v}
    (R : Representation K) :
    (representationToUniversalElement R).toCorepresentableBy =
      Functor.corepresentableByEquiv.symm R.ψ := by
  apply Functor.CorepresentableBy.ext
  show (ConcreteCategory.hom (K.map (𝟙 R.r)))
      ((Functor.corepresentableByEquiv.symm R.ψ).homEquiv (𝟙 R.r)) =
    (Functor.corepresentableByEquiv.symm R.ψ).homEquiv (𝟙 R.r)
  rw [K.map_id]
  -- The identity map sends the element to itself.
  simp

-- Lean proof: representations and universal elements correspond.
/-- Universal elements of `K` correspond bijectively to representations
of `K`. -/
def universalElementEquivRepresentation
    {K : D ⥤ Type v} :
    UniversalElement K ≃ Representation K where
  toFun := UniversalElement.toRepresentation
  invFun := representationToUniversalElement
  left_inv := by
    intro ue
    -- Compose the two conversions, then simplify a corepresentation.
    have hρ : Functor.corepresentableByEquiv.symm
        (Functor.corepresentableByEquiv ue.toCorepresentableBy) =
          ue.toCorepresentableBy :=
      Equiv.symm_apply_apply _ _
    cases ue with
    | mk r e factor factor_eq factor_unique =>
      simp only [UniversalElement.toRepresentation,
        representationToUniversalElement,
        representationEquivCorepresentableBy,
        UniversalElement.toCorepresentableBy] at hρ ⊢
      congr 1
      refine
        (congrArg (fun ρ : K.CorepresentableBy r => ρ.homEquiv (𝟙 r)) hρ).trans ?_
      show (ConcreteCategory.hom (K.map (𝟙 r))) e = e
      rw [K.map_id]
      simp
  right_inv := by
    intro R
    simp only [UniversalElement.toRepresentation]
    rw [toCorepresentableBy_representationToUniversalElement]
    cases R with
    | mk r ψ =>
      dsimp only
      congr 1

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

/-! ## 3. Coproducts and colimits -/

section CoproductsAndColimits

variable {C : Type u} [Category.{v} C]

-- Lean definition: coproduct diagram.
/-- A coproduct diagram for two objects `a` and `b` with codomain `c`. -/
def IsCoproductDiagram
    {a b c : C} (i : a ⟶ c) (j : b ⟶ c) :
    Prop :=
  -- Every pair of arrows from `a` and `b` has a unique extension.
  ∀ (d : C) (f : a ⟶ d) (g : b ⟶ d),
    ∃! h : c ⟶ d, i ≫ h = f ∧ j ≫ h = g

-- Lean proof: the chosen coproduct is a coproduct diagram.
/-- Mathlib's binary coproduct is a coproduct diagram. -/
theorem coprod_isCoproductDiagram
    (a b : C) [HasBinaryCoproduct a b] :
    IsCoproductDiagram
      (coprod.inl : a ⟶ a ⨿ b)
      (coprod.inr : b ⟶ a ⨿ b) := by
  intro d f g
  refine ⟨coprod.desc f g, ⟨coprod.inl_desc f g, coprod.inr_desc f g⟩, ?_⟩
  intro h hh
  -- Two maps out of a coproduct are equal if their components agree.
  apply coprod.hom_ext
  · rw [hh.1, coprod.inl_desc]
  · rw [hh.2, coprod.inr_desc]

-- Lean definition: colimit as a universal cocone.
/-- Mathlib's `IsColimit` is the universal property of a colimit cocone. -/
abbrev IsColimitCocone
    {J : Type u} [Category.{v} J]
    {C' : Type u} [Category.{v} C']
    {F : J ⥤ C'} (t : Cocone F) :=
  IsColimit t

-- Lean proof: colimit cocones are unique up to isomorphism.
/-- Colimit cocones of a functor are unique up to isomorphism. -/
theorem colimit_unique
    {J : Type u} [Category.{v} J]
    {C' : Type u} [Category.{v} C']
    {F : J ⥤ C'} {t₁ t₂ : Cocone F}
    (h₁ : IsColimitCocone t₁) (h₂ : IsColimitCocone t₂) :
    Nonempty (t₁.pt ≅ t₂.pt) :=
  ⟨h₁.coconePointUniqueUpToIso h₂⟩

-- Lean definition: coequalizer diagram.
/-- A coequalizer diagram for a parallel pair `f g : a ⟶ b` and `u : b ⟶ e`. -/
def IsCoequalizerDiagram
    {a b e : C} (f g : a ⟶ b) (u : b ⟶ e) :
    Prop :=
  -- `u` equalizes `f` and `g`, and every equalizing arrow factors uniquely.
  f ≫ u = g ≫ u ∧
    ∀ {c : C} (h : b ⟶ c), f ≫ h = g ≫ h →
      ∃! h' : e ⟶ c, u ≫ h' = h

-- Lean proof: the chosen coequalizer is a coequalizer diagram.
/-- Mathlib's coequalizer is a coequalizer diagram. -/
theorem coequalizer_isCoequalizerDiagram
    {a b : C} (f g : a ⟶ b) [HasCoequalizer f g] :
    IsCoequalizerDiagram f g (coequalizer.π f g) := by
  refine ⟨coequalizer.condition f g, ?_⟩
  intro c h hh
  refine ⟨coequalizer.desc h hh, coequalizer.π_desc h hh, ?_⟩
  intro h' hh'
  -- Two maps out of a coequalizer are equal if their components agree.
  apply coequalizer.hom_ext
  rw [hh', coequalizer.π_desc]

-- Lean definition: pushout diagram.
/-- A pushout diagram for two arrows `f` and `g` with a common domain. -/
def IsPushoutDiagram
    {a b c r : C} (f : a ⟶ b) (g : a ⟶ c)
    (u : b ⟶ r) (v : c ⟶ r) :
    Prop :=
  IsPushout f g u v

-- Lean proof: the chosen pushout is a pushout diagram.
/-- Mathlib's pushout is a pushout diagram. -/
theorem pushout_isPushoutDiagram
    {a b c : C} (f : a ⟶ b) (g : a ⟶ c)
    [HasPushout f g] :
    IsPushoutDiagram f g (pushout.inl f g) (pushout.inr f g) :=
  IsPushout.of_hasPushout f g

-- Lean definition: cokernel pair.
/-- The cokernel pair of an arrow `f` is the pushout of `f` with itself. -/
def IsCokernelPair
    {a b r : C} (f : a ⟶ b) (u v : b ⟶ r) :
    Prop :=
  IsPushoutDiagram f f u v

end CoproductsAndColimits

/-! ## 4. Products and limits -/

section ProductsAndLimits

variable {C : Type u} [Category.{v} C]

-- Lean definition: terminal object as an empty limit.
/-- Mathlib's `IsTerminal` is the limit of the empty diagram. -/
abbrev IsTerminalLimit (X : C) :=
  IsTerminal X

-- Lean definition: product diagram.
/-- A product diagram for two objects `a` and `b` with object `p`. -/
def IsProductDiagram
    {a b p : C} (p₁ : p ⟶ a) (p₂ : p ⟶ b) :
    Prop :=
  -- Every pair of arrows to `a` and `b` factors uniquely through `p`.
  ∀ {d : C} (f : d ⟶ a) (g : d ⟶ b),
    ∃! h : d ⟶ p, h ≫ p₁ = f ∧ h ≫ p₂ = g

-- Lean proof: the chosen binary product is a product diagram.
/-- Mathlib's binary product is a product diagram. -/
theorem prod_isProductDiagram
    (a b : C) [HasBinaryProduct a b] :
    IsProductDiagram
      (prod.fst : a ⨯ b ⟶ a)
      (prod.snd : a ⨯ b ⟶ b) := by
  intro d f g
  refine ⟨prod.lift f g, ⟨prod.lift_fst f g, prod.lift_snd f g⟩, ?_⟩
  intro h hh
  -- Two maps into a product are equal if their components agree.
  apply prod.hom_ext
  · rw [hh.1, prod.lift_fst]
  · rw [hh.2, prod.lift_snd]

-- Lean definition: limit as a universal cone.
/-- Mathlib's `IsLimit` is the universal property of a limit cone. -/
abbrev IsLimitCone
    {J : Type u} [Category.{v} J]
    {C' : Type u} [Category.{v} C']
    {F : J ⥤ C'} (t : Cone F) :=
  IsLimit t

-- Lean proof: limit cones are unique up to isomorphism.
/-- Limit cones of a functor are unique up to isomorphism. -/
theorem limit_unique
    {J : Type u} [Category.{v} J]
    {C' : Type u} [Category.{v} C']
    {F : J ⥤ C'} {t₁ t₂ : Cone F}
    (h₁ : IsLimitCone t₁) (h₂ : IsLimitCone t₂) :
    Nonempty (t₁.pt ≅ t₂.pt) :=
  ⟨h₁.conePointUniqueUpToIso h₂⟩

-- Lean definition: equalizer diagram.
/-- An equalizer diagram for a parallel pair `f g : b ⟶ a` and `e : d ⟶ b`. -/
def IsEqualizerDiagram
    {a b d : C} (f g : b ⟶ a) (e : d ⟶ b) :
    Prop :=
  -- `e` equalizes `f` and `g`, and every equalizing arrow factors uniquely.
  e ≫ f = e ≫ g ∧
    ∀ {c : C} (h : c ⟶ b), h ≫ f = h ≫ g →
      ∃! h' : c ⟶ d, h' ≫ e = h

-- Lean proof: the chosen equalizer is an equalizer diagram.
/-- Mathlib's equalizer is an equalizer diagram. -/
theorem equalizer_isEqualizerDiagram
    {a b : C} (f g : b ⟶ a) [HasEqualizer f g] :
    IsEqualizerDiagram f g (equalizer.ι f g) := by
  refine ⟨equalizer.condition f g, ?_⟩
  intro c h hh
  refine ⟨equalizer.lift h hh, equalizer.lift_ι h hh, ?_⟩
  intro h' hh'
  -- Two maps into an equalizer are equal if their components agree.
  apply equalizer.hom_ext
  rw [hh', equalizer.lift_ι]

-- Lean definition: pullback diagram.
/-- A pullback diagram for two arrows `f` and `g` with a common codomain. -/
def IsPullbackDiagram
    {P X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : P ⟶ X) (q : P ⟶ Y) :
    Prop :=
  IsPullback p q f g

-- Lean proof: the chosen pullback is a pullback diagram.
/-- Mathlib's pullback is a pullback diagram. -/
theorem pullback_isPullbackDiagram
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    IsPullbackDiagram f g (pullback.fst f g) (pullback.snd f g) :=
  IsPullback.of_hasPullback f g

-- Lean definition: kernel pair.
/-- The kernel pair of an arrow `f` is the pullback of `f` with itself. -/
def IsKernelPair
    {a b d : C} (f : b ⟶ a) (p q : d ⟶ b) :
    Prop :=
  IsPullbackDiagram f f p q

end ProductsAndLimits

/-! ## 5. Categories with finite products -/

section FiniteProducts

variable {C : Type u} [Category.{v} C]

-- Lean proof: binary products and a terminal object give all finite products.
/-- Binary products and a terminal object give all finite products. -/
theorem finiteProducts_of_terminal_binary
    [HasBinaryProducts C] [HasTerminal C] :
    HasFiniteProducts C :=
  hasFiniteProducts_of_has_binary_and_terminal

-- Lean definition: diagonal map.
/-- The diagonal map `X ⟶ X ⨯ X`. -/
def diagonalMap (X : C) [HasBinaryProduct X X] : X ⟶ X ⨯ X :=
  prod.lift (𝟙 X) (𝟙 X)

-- Lean proof of the naturality of the diagonal.
/-- The diagonal map is natural in `X`. -/
theorem diagonalMap_natural
    {X Y : C} (f : X ⟶ Y)
    [HasBinaryProduct X X] [HasBinaryProduct Y Y] :
    diagonalMap X ≫ prod.map f f = f ≫ diagonalMap Y :=
  prod.diag_map f

-- Lean definition: the canonical product isomorphisms.
/-- Mac Lane's associator `a × (b × c) ≅ (a × b) × c`. -/
def productAssociator
    (a b c : C) [HasBinaryProducts C] :
    a ⨯ (b ⨯ c) ≅ (a ⨯ b) ⨯ c :=
  (prod.associator a b c).symm

-- Lean definition: the canonical product isomorphisms.
/-- The left unit isomorphism `⊤_ C ⨯ a ≅ a`. -/
def productLeftUnitor
    (a : C) [HasTerminal C] [HasBinaryProducts C] :
    (⊤_ C) ⨯ a ≅ a :=
  Limits.prod.leftUnitor a

-- Lean definition: the canonical product isomorphisms.
/-- The right unit isomorphism `a ⨯ ⊤_ C ≅ a`. -/
def productRightUnitor
    (a : C) [HasTerminal C] [HasBinaryProducts C] :
    a ⨯ (⊤_ C) ≅ a :=
  Limits.prod.rightUnitor a

end FiniteProducts

/-! ## 6. Groups in categories -/

section GroupsInCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

-- Lean definition: monoid in a category.
/-- A monoid object in the cartesian monoidal category `C`. -/
abbrev MonoidIn (c : C) := MonObj c

-- Lean definition: group in a category.
/-- A group object in the cartesian monoidal category `C`. -/
abbrev GroupIn (c : C) := GrpObj c

-- Lean proof: monoids and groups correspond to representable functors.
/-- A monoid object on `c` exists if and only if `c` represents a functor
to monoids. -/
theorem monoid_in_category_iff_representableBy (c : C) :
    Nonempty (MonObj c) ↔
      ∃ (M : Cᵒᵖ ⥤ MonCat.{v}),
        Nonempty ((M ⋙ forget MonCat).RepresentableBy c) := by
  constructor
  · rintro ⟨h⟩
    -- Build the Yoneda functor to monoids and its representation.
    exact ⟨@yonedaMonObj C _ _ c h,
      ⟨@yonedaMonObjRepresentableBy C _ _ c h⟩⟩
  · rintro ⟨M, ⟨α⟩⟩
    -- A representing object gives a monoid structure.
    exact ⟨MonObj.ofRepresentableBy c M α⟩

-- Lean proof: monoids and groups correspond to representable functors.
/-- A group object on `c` exists if and only if `c` represents a functor
to groups. -/
theorem group_in_category_iff_representableBy (c : C) :
    Nonempty (GrpObj c) ↔
      ∃ (G : Cᵒᵖ ⥤ GrpCat.{v}),
        Nonempty ((G ⋙ forget GrpCat).RepresentableBy c) := by
  constructor
  · rintro ⟨h⟩
    -- Build the Yoneda functor to groups and its representation.
    exact ⟨@yonedaGrpObj C _ _ c h,
      ⟨@yonedaGrpObjRepresentableBy C _ _ c h⟩⟩
  · rintro ⟨G, ⟨α⟩⟩
    -- A representing object gives a group structure.
    exact ⟨GrpObj.ofRepresentableBy c G α⟩

end GroupsInCategories

/-! ## 7. Colimits of representable functors -/

section ColimitsOfRepresentables

variable {D : Type u} [Category.{v} D]

-- Lean definition: category of elements.
/-- The category of elements of a functor `K : D ⥤ Type v`. -/
abbrev categoryOfElements (K : D ⥤ Type v) :=
  Functor.Elements K

-- Lean proof: every functor is a colimit of representable functors.
/-- Any functor `K : D ⥤ Type v` is a colimit of representable functors. -/
def colimit_of_representables (K : D ⥤ Type v) :
    IsColimit (Functor.Elements.shrinkCoyonedaCocone K) :=
  Functor.Elements.isColimitShrinkCoyonedaCocone K

end ColimitsOfRepresentables

end CategoriesBook.Ch3
