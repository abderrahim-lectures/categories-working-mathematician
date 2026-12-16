import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-!
# Categories for the Working Mathematician — Chapter XII, Lean companion

Each declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The declarations cover the internal categories of XII.1, the nerve of XII.2,
2-categories and their operations in XII.3 and XII.4, single-set categories in
XII.5, bicategories in XII.6 and XII.7, and crossed modules in XII.8.
-/

noncomputable section

namespace CategoriesBook.Ch12

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ## 1. Internal categories -/

-- Lean definition: internal category (Definition 12.1).
/-- An internal category in a category `E` (Mac Lane XII.1).

`C0` is the object of objects, `C1` the object of arrows, `i` the identity,
`d0` and `d1` the domain and codomain, and `γ` the composition on the
pullback `P` of `d0` and `d1`. The axioms are the unit, domain, codomain
and associativity laws of a category. -/
structure InternalCategory
    (E : Type u) [Category.{v} E] where
  -- Objects and arrows.
  C0 : E
  C1 : E
  -- Identity, domain, and codomain arrows.
  i : C0 ⟶ C1
  d0 : C1 ⟶ C0
  d1 : C1 ⟶ C0
  -- Composition is defined on the pullback of `d1` and `d0`.
  P : E
  π1 : P ⟶ C1
  π2 : P ⟶ C1
  pullback : IsPullback π1 π2 d1 d0
  γ : P ⟶ C1
  -- The identity is a unit for domain and codomain.
  id_dom : i ≫ d0 = 𝟙 C0
  id_cod : i ≫ d1 = 𝟙 C0
  -- Composition keeps the outer domain and codomain.
  comp_d0 : γ ≫ d0 = π1 ≫ d0
  comp_d1 : γ ≫ d1 = π2 ≫ d1
  -- The right unit law: composing with an identity gives back the arrow.
  unit_right : ∀ {W : E} (f : W ⟶ C1),
    pullback.lift f (f ≫ d1 ≫ i)
      (by rw [Category.assoc, Category.assoc, id_dom, Category.comp_id]) ≫ γ = f
  -- The left unit law.
  unit_left : ∀ {W : E} (f : W ⟶ C1),
    pullback.lift (f ≫ d0 ≫ i) f
      (by rw [Category.assoc, Category.assoc, id_cod, Category.comp_id]) ≫ γ = f
  -- Composition is associative.
  assoc : ∀ {W : E} (f g h : W ⟶ C1)
      (hf : f ≫ d1 = g ≫ d0) (hg : g ≫ d1 = h ≫ d0),
    pullback.lift f (pullback.lift g h hg ≫ γ)
        (by
          -- The two composites agree on the shared endpoint.
          rw [Category.assoc, comp_d0, ← Category.assoc,
            pullback.lift_fst]; exact hf) ≫ γ =
      pullback.lift (pullback.lift f g hf ≫ γ) h
        (by
          -- The other composite agrees too.
          rw [Category.assoc, comp_d1, ← Category.assoc,
            pullback.lift_snd]; exact hg) ≫ γ

/-- The composite of a composable pair in an internal category. -/
def InternalCategory.comp
    {E : Type u} [Category.{v} E] (C : InternalCategory E)
    {W : E} (f g : W ⟶ C.C1) (h : f ≫ C.d1 = g ≫ C.d0) :
    W ⟶ C.C1 :=
  C.pullback.lift f g h ≫ C.γ

-- Lean definition: internal functor (Definition 12.4).
/-- An internal functor between two internal categories in the same category
(Mac Lane XII.1). -/
structure InternalFunctor
    {E : Type u} [Category.{v} E] (C D : InternalCategory E) where
  -- The action on objects and on arrows.
  f0 : C.C0 ⟶ D.C0
  f1 : C.C1 ⟶ D.C1
  -- The functor respects identities, domains, and codomains.
  map_id : C.i ≫ f1 = f0 ≫ D.i
  map_d0 : C.d0 ≫ f0 = f1 ≫ D.d0
  map_d1 : C.d1 ≫ f0 = f1 ≫ D.d1
  -- The functor respects composition.
  map_comp : ∀ {W : E} (f g : W ⟶ C.C1) (h : f ≫ C.d1 = g ≫ C.d0),
    C.comp f g h ≫ f1 =
      D.comp (f ≫ f1) (g ≫ f1)
        (by
          -- Check that the images of `f` and `g` are composable in `D`.
          calc (f ≫ f1) ≫ D.d1 = f ≫ (f1 ≫ D.d1) := Category.assoc f f1 D.d1
            _ = f ≫ (C.d1 ≫ f0) := by rw [← map_d1]
            _ = (f ≫ C.d1) ≫ f0 := (Category.assoc f C.d1 f0).symm
            _ = (g ≫ C.d0) ≫ f0 := by rw [h]
            _ = g ≫ (C.d0 ≫ f0) := Category.assoc g C.d0 f0
            _ = g ≫ (f1 ≫ D.d0) := by rw [map_d0]
            _ = (g ≫ f1) ≫ D.d0 := (Category.assoc g f1 D.d0).symm)

/-! ## 2. The nerve of a category -/

-- Lean definition: simplices of the nerve (Definition 12.6).
/-- The type of `n`-simplices of the nerve of a category: length `n`
composable strings of arrows (Mac Lane XII.2). -/
abbrev nerveSimplex (C : Type u) [Category.{v} C] (n : ℕ) :=
  ComposableArrows C n

-- Lean definition: the nerve as a simplicial set (Definition 12.6).
/-- The nerve of a category, as a simplicial set (Mac Lane XII.2). -/
def nerveSimplicialSet (C : Type u) [Category.{v} C] : SSet.{max u v} :=
  nerve C

-- Lean proof of Proposition 12.8 (first face).
/-- The first face map deletes the first arrow of a composable pair. -/
theorem nerve_face_zero
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (nerve C).δ 0 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ g :=
  nerve.δ₀_mk₂_eq f g

-- Lean proof of Proposition 12.9 (middle face).
/-- The middle face map replaces a composable pair by its composite. -/
theorem nerve_face_middle
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (nerve C).δ 1 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ (f ≫ g) :=
  nerve.δ₁_mk₂_eq f g

-- Lean proof of Proposition 12.10 (last face).
/-- The last face map deletes the last arrow of a composable pair. -/
theorem nerve_face_last
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (nerve C).δ 2 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ f :=
  nerve.δ₂_mk₂_eq f g

/-! ## 3. 2-categories -/

-- Lean definition: 2-category (Definition 12.11).
/-- A 2-category is a strict bicategory (Mac Lane XII.3). In Mathlib the
condition is `CategoryTheory.Bicategory.Strict`. -/
abbrev TwoCategory
    (B : Type u) [CategoryTheory.Bicategory.{w, v, u} B] : Prop :=
  CategoryTheory.Bicategory.Strict (B := B)

-- Lean example: the 2-category Cat (Example 12.12).
/-- The category `Cat` of small categories, functors and natural
transformations is a 2-category. -/
theorem cat_is_two_category :
    CategoryTheory.Bicategory.Strict (B := CategoryTheory.Cat.{v, u}) :=
  inferInstance

-- Lean proof of Proposition 12.13 (middle four exchange).
/-- The middle four exchange law: horizontal and vertical composition of
2-cells commute (Mac Lane XII.3, equation (9)). -/
theorem middle_four_exchange
    {B : Type u} [CategoryTheory.Bicategory.{w, v, u} B]
    {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    CategoryTheory.Bicategory.whiskerLeft f θ ≫
        CategoryTheory.Bicategory.whiskerRight η i =
    CategoryTheory.Bicategory.whiskerRight η h ≫
        CategoryTheory.Bicategory.whiskerLeft g θ :=
  CategoryTheory.Bicategory.whisker_exchange η θ

/-! ## 4. Operations in 2-categories -/

-- Lean definition: adjunction in a 2-category (Definition 12.14).
/-- An adjunction `f ⊣ g` in a 2-category, with unit and counit satisfying
the two triangle identities (Mac Lane XII.4). -/
abbrev TwoAdjunction
    {B : Type u} [CategoryTheory.Bicategory.{w, v, u} B]
    {a b : B} (f : a ⟶ b) (g : b ⟶ a) :=
  CategoryTheory.Bicategory.Adjunction f g

-- Lean definition: 2-functor (Definition 12.15).
/-- A 2-functor between 2-categories is a strict pseudofunctor. -/
abbrev TwoFunctor
    (B : Type u) [CategoryTheory.Bicategory.{w, v, u} B]
    (C : Type u) [CategoryTheory.Bicategory.{w, v, u} C] :=
  CategoryTheory.StrictPseudofunctor B C

/-! ## 5. Single-set categories -/

-- Lean definition: single-set category (Definition 12.16).
/-- A category described by its set `X` of arrows alone (Mac Lane XII.5).
The maps `s` and `t` give source and target, and `comp x y h` is the
composite defined when `s x = t y`. -/
structure SingleSetCategory (X : Type u) where
  -- Source and target maps.
  s : X → X
  t : X → X
  -- Composition of `x` and `y`, defined when `s x = t y`.
  comp : (x y : X) → s x = t y → X
  comp_s : ∀ (x y : X) (h : s x = t y),
    s (comp x y h) = s y
  comp_t : ∀ (x y : X) (h : s x = t y),
    t (comp x y h) = t x
  -- Sources and targets are idempotent.
  s_s : ∀ x, s (s x) = s x
  t_s : ∀ x, t (s x) = s x
  t_t : ∀ x, t (t x) = t x
  s_t : ∀ x, s (t x) = t x
  -- The identity laws hold for every arrow.
  comp_s_id : ∀ x, comp x (s x) (by rw [t_s x]) = x
  comp_t_id : ∀ x, comp (t x) x (s_t x) = x
  -- Composition is associative.
  assoc : ∀ {x y z : X} (h1 : s x = t y) (h2 : s y = t z),
    comp x (comp y z h2)
        (by rw [comp_t y z h2]; exact h1) =
      comp (comp x y h1) z
        (by rw [comp_s x y h1]; exact h2)

/-- An arrow whose source is itself also has itself as target. -/
theorem SingleSetCategory.t_eq_of_s_eq
    {X : Type u} (C : SingleSetCategory X) {x : X}
    (h : C.s x = x) : C.t x = x :=
  calc C.t x = C.t (C.s x) := by rw [h]
    _ = C.s x := C.t_s x
    _ = x := h

/-- An arrow whose target is itself also has itself as source. -/
theorem SingleSetCategory.s_eq_of_t_eq
    {X : Type u} (C : SingleSetCategory X) {x : X}
    (h : C.t x = x) : C.s x = x :=
  calc C.s x = C.s (C.t x) := by rw [h]
    _ = C.t x := C.s_t x
    _ = x := h

-- Lean proof of Proposition 12.17 (identity arrows).
/-- An arrow `x` of a single-set category is an identity when `x = s x`, and
this is equivalent to `x = t x` (Mac Lane XII.5). -/
theorem isIdentity_iff
    {X : Type u} (C : SingleSetCategory X) (x : X) :
    C.s x = x ↔ C.t x = x :=
  ⟨C.t_eq_of_s_eq, C.s_eq_of_t_eq⟩

/-! ## 6. Bicategories -/

-- Lean definition: bicategory (Definition 12.19).
set_option linter.checkUnivs false in
/-- The type of bicategory structures on `B`, following Mathlib. -/
abbrev Bicategory (B : Type u) :=
  CategoryTheory.Bicategory.{w, v, u} B

-- Lean proof of Proposition 12.21 (pentagon axiom).
/-- The pentagon coherence axiom for the associator of a bicategory
(Mac Lane XII.6, diagram (7)). -/
theorem bicategory_pentagon
    {B : Type u} [CategoryTheory.Bicategory.{w, v, u} B]
    {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    CategoryTheory.Bicategory.whiskerRight
        (CategoryTheory.Bicategory.associator f g h).hom i ≫
      (CategoryTheory.Bicategory.associator f (g ≫ h) i).hom ≫
      CategoryTheory.Bicategory.whiskerLeft f
        (CategoryTheory.Bicategory.associator g h i).hom =
    (CategoryTheory.Bicategory.associator (f ≫ g) h i).hom ≫
      (CategoryTheory.Bicategory.associator f g (h ≫ i)).hom :=
  CategoryTheory.Bicategory.pentagon f g h i

/-! ## 7. Examples of bicategories -/

-- Lean example: monoidal categories as bicategories (Example 12.22).
/-- Every monoidal category gives a bicategory with one 0-cell: its objects
are the 1-cells, its tensor product is horizontal composition, and its arrows
are the 2-cells (Mac Lane XII.7). -/
abbrev monoidalToBicategory
    (C : Type u) [Category.{v} C] [MonoidalCategory C] :=
  CategoryTheory.MonoidalSingleObj C

-- Lean example: the bicategory attached to a monoidal category (Example 12.22).
set_option warn.classDefReducibility false in
/-- The one-object bicategory attached to a monoidal category is a
bicategory. -/
def monoidalToBicategory_is_bicategory
    (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    CategoryTheory.Bicategory.{v, u, 0} (monoidalToBicategory C) :=
  inferInstance

/-! ## 8. Crossed modules and categories in Grp -/

-- Lean definition: crossed module (Definition 12.24).
/-- A crossed module (Mac Lane XII.8): groups `H` and `P`, an action of `P`
on `H`, and a homomorphism `α : H → P` that respects the action. -/
structure CrossedModule (H P : Type u) [Group H] [Group P] where
  -- The action of `P` on `H`.
  act : P → H → H
  act_one : ∀ h : H, act 1 h = h
  act_mul : ∀ (p q : P) (h : H), act q (act p h) = act (q * p) h
  act_mul_hom : ∀ (p : P) (h k : H),
    act p (h * k) = act p h * act p k
  -- The homomorphism `α` from `H` to `P`.
  α : H →* P
  -- Equivariance: `α (p · h) = p α(h) p⁻¹`.
  respect : ∀ (p : P) (h : H), α (act p h) = p * α h * p⁻¹

/-- The action in a crossed module fixes the identity element. -/
lemma CrossedModule.act_one_arg
    {H P : Type u} [Group H] [Group P]
    (M : CrossedModule H P) (p : P) : M.act p 1 = 1 := by
  -- Compare the two sides of the product law at `1 * 1`.
  have h := M.act_mul_hom p 1 1
  rw [mul_one] at h
  -- Rewrite one factor so that both sides share the same left factor.
  have h' : M.act p 1 * 1 = M.act p 1 * M.act p 1 := by
    rw [mul_one]
    exact h
  exact (mul_left_cancel h').symm

/-- The action in a crossed module preserves inverses. -/
lemma CrossedModule.act_inv
    {H P : Type u} [Group H] [Group P]
    (M : CrossedModule H P) (p : P) (h : H) :
    M.act p h⁻¹ = (M.act p h)⁻¹ := by
  -- It is enough to show the product with `M.act p h` equals `1`.
  apply mul_left_cancel (a := M.act p h)
  calc M.act p h * M.act p h⁻¹ = M.act p (h * h⁻¹) :=
      (M.act_mul_hom p h h⁻¹).symm
    _ = M.act p 1 := by rw [mul_inv_cancel]
    _ = 1 := M.act_one_arg p
    _ = M.act p h * (M.act p h)⁻¹ := (mul_inv_cancel (M.act p h)).symm

-- Lean definition: group category data (Definition 12.27).
/-- The data of a composition on groups `C0` and `C1` used in Mac Lane XII.8.
The function `comp` extends the partial composition to all pairs; the axioms
restrict its behaviour to composable pairs. -/
structure GroupCategoryData (C0 C1 : Type u) [Group C0] [Group C1] where
  -- Domain and codomain homomorphisms.
  d0 : C1 →* C0
  d1 : C1 →* C0
  -- The identity homomorphism.
  i : C0 →* C1
  d0_i : ∀ b : C0, d0 (i b) = b
  d1_i : ∀ b : C0, d1 (i b) = b
  -- The composition operation and its domain and codomain laws.
  comp : C1 → C1 → C1
  comp_d0 : ∀ f g : C1, d1 f = d0 g → d0 (comp f g) = d0 f
  comp_d1 : ∀ f g : C1, d1 f = d0 g → d1 (comp f g) = d1 g
  comp_id_right : ∀ f : C1, comp f (i (d1 f)) = f
  comp_id_left : ∀ f : C1, comp (i (d0 f)) f = f
  -- Associativity and exchange laws.
  assoc : ∀ f g h : C1, d1 f = d0 g → d1 g = d0 h →
    comp (comp f g) h = comp f (comp g h)
  exchange : ∀ f₁ f₂ g₁ g₂ : C1, d1 f₁ = d0 g₁ → d1 f₂ = d0 g₂ →
    comp (f₁ * f₂) (g₁ * g₂) = comp f₁ g₁ * comp f₂ g₂

namespace GroupCategoryData

variable {C0 C1 : Type u} [Group C0] [Group C1] (C : GroupCategoryData C0 C1)

/-- The domain map sends inverses to inverses. -/
lemma d0_inv (x : C1) : C.d0 x⁻¹ = (C.d0 x)⁻¹ := map_inv C.d0 x

/-- The codomain map sends inverses to inverses. -/
lemma d1_inv (x : C1) : C.d1 x⁻¹ = (C.d1 x)⁻¹ := map_inv C.d1 x

-- Lean proof of Theorem 12.28 (composition formula).
/-- In a category object in `Grp`, the composite `g ∘ f` is determined by
the group product: `g ∘ f = f (1_b)^{-1} g` (Mac Lane XII.8). -/
theorem comp_formula
    (f g : C1) (h : C.d1 f = C.d0 g) :
    C.comp f g = f * (C.i (C.d1 f))⁻¹ * g := by
  -- Write `b` for the common endpoint of `f` and `g`.
  let b : C0 := C.d1 f
  -- Let `e` be the identity arrow at `b`.
  let e : C1 := C.i b
  have he0 : C.d0 e = b := C.d0_i b
  have he1 : C.d1 e = b := C.d1_i b
  have hd0g : C.d0 g = b := h.symm
  have hd1f : C.d1 f = b := rfl
  -- Group identities simplify products with `e` and its inverse.
  have hf_eq : f * (e⁻¹ * e) = f := by group
  have hg_eq : e * (e⁻¹ * g) = g := by group
  -- The arrows `f` and `e` are composable.
  have cond_f_e : C.d1 f = C.d0 e := by
    rw [he0]
  -- The two middle factors are composable.
  have cond1b : C.d1 (e⁻¹ * e) = C.d0 (e⁻¹ * g) := by
    calc C.d1 (e⁻¹ * e) = (C.d1 e)⁻¹ * C.d1 e := by rw [map_mul, C.d1_inv]
      _ = b⁻¹ * b := by rw [he1]
      _ = (C.d0 e)⁻¹ * C.d0 g := by rw [he0, hd0g]
      _ = C.d0 e⁻¹ * C.d0 g := by rw [← C.d0_inv e]
      _ = C.d0 (e⁻¹ * g) := by rw [map_mul]
  -- Exchange turns the product of composites into a composite of products.
  have hraw1 := C.exchange f (e⁻¹ * e) e (e⁻¹ * g) cond_f_e cond1b
  rw [hf_eq, hg_eq] at hraw1
  have cond_einv : C.d1 e⁻¹ = C.d0 e⁻¹ := by
    rw [C.d1_inv, C.d0_inv, he1, he0]
  have cond_e_g : C.d1 e = C.d0 g := by
    rw [he1]
    exact hd0g.symm
  have hraw2 := C.exchange e⁻¹ e e⁻¹ g cond_einv cond_e_g
  -- The left and right unit laws simplify the outer factors.
  have hfe : C.comp f e = f := C.comp_id_right f
  have hce : C.comp e g = g := by
    change C.comp (C.i (C.d1 f)) g = g
    rw [h]
    exact C.comp_id_left g
  have hstep1 : C.comp f g = f * ((C.comp e⁻¹ e⁻¹) * g) := by
    rw [hraw1, hfe, hraw2, hce]
  -- Compute `C.comp e⁻¹ e⁻¹ * e` with one more exchange step.
  have hcee : C.comp e e = e := by
    change C.comp (C.i b) (C.i b) = C.i b
    have hleft := C.comp_id_left (C.i b)
    rw [show C.d0 (C.i b) = b from C.d0_i b] at hleft
    exact hleft
  have cond_ee : C.d1 (e⁻¹ * e) = C.d0 (e⁻¹ * e) := by
    calc C.d1 (e⁻¹ * e) = (C.d1 e)⁻¹ * C.d1 e := by rw [map_mul, C.d1_inv]
      _ = b⁻¹ * b := by rw [he1]
      _ = (C.d0 e)⁻¹ * C.d0 e := by rw [he0]
      _ = C.d0 e⁻¹ * C.d0 e := by rw [← C.d0_inv e]
      _ = C.d0 (e⁻¹ * e) := by rw [map_mul]
  have hcond_ee1 : C.d1 e = C.d0 e := by rw [he1, he0]
  have hex1 := C.exchange e (e⁻¹ * e) e (e⁻¹ * e) hcond_ee1 cond_ee
  rw [show e * (e⁻¹ * e) = e from by group] at hex1
  have hex2 := C.exchange e⁻¹ e e⁻¹ e cond_einv hcond_ee1
  rw [hcee] at hex2
  rw [hex2, hcee] at hex1
  have hXe : C.comp e⁻¹ e⁻¹ * e = 1 := by
    calc C.comp e⁻¹ e⁻¹ * e = e⁻¹ * (e * (C.comp e⁻¹ e⁻¹ * e)) := by group
      _ = e⁻¹ * e := by rw [← hex1]
      _ = 1 := by group
  have hXX : C.comp e⁻¹ e⁻¹ = e⁻¹ := by
    calc C.comp e⁻¹ e⁻¹ = C.comp e⁻¹ e⁻¹ * e * e⁻¹ := by group
      _ = 1 * e⁻¹ := by rw [hXe]
      _ = e⁻¹ := by rw [one_mul]
  rw [hstep1, hXX]
  dsimp only [e, b]
  rw [← mul_assoc]

end GroupCategoryData

end CategoriesBook.Ch12
