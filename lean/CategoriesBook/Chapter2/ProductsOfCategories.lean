import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Functor.Category

/-!
# Categories for the Working Mathematician — Chapter II, Lean companion

Products of categories and bifunctors: the product category and its
projections, the universal property, products of functors, the
commutativity condition of a bifunctor, and the equivalence between the
opposite of a product and the product of the opposites.
Each declaration matches a `lean` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch2

universe u v

open CategoryTheory Opposite

/-! ## 3. Products of Categories -/

-- Lean definition: product category and projections.
/-- The product category `B × C`. -/
@[instance_reducible]
def productCategory
    (B C : Type u)
    [Category.{v} B]
    [Category.{v} C] :
    Category.{v} (B × C) :=
  inferInstance

-- Lean definition: product category and projections.
/-- The first projection `B × C ⥤ B`. -/
def prodFst
    (B C : Type u)
    [Category.{v} B]
    [Category.{v} C] :
    B × C ⥤ B :=
  CategoryTheory.Prod.fst B C

-- Lean definition: product category and projections.
/-- The second projection `B × C ⥤ C`. -/
def prodSnd
    (B C : Type u)
    [Category.{v} B]
    [Category.{v} C] :
    B × C ⥤ C :=
  CategoryTheory.Prod.snd B C

-- Lean proof of Proposition 2.16 (universal property of the product).
/-- The functor `D ⥤ B × C` determined by `R : D ⥤ B` and `T : D ⥤ C`. -/
def prodLift
    {D B C : Type u}
    [Category.{v} D]
    [Category.{v} B]
    [Category.{v} C]
    (R : D ⥤ B)
    (T : D ⥤ C) :
    D ⥤ B × C :=
  R.prod' T

-- Lean proof of Proposition 2.16 (universal property of the product).
/-- The product projections satisfy the universal property of
Mac Lane, II.3, (2). -/
theorem prodLift_unique
    {D B C : Type u}
    [Category.{v} D]
    [Category.{v} B]
    [Category.{v} C]
    (F : D ⥤ B × C)
    (R : D ⥤ B)
    (T : D ⥤ C)
    (hP : F ⋙ prodFst B C = R)
    (hQ : F ⋙ prodSnd B C = T) :
    F = prodLift R T := by
  -- Use the two projection equations to rewrite `F`.
  cases hP
  cases hQ
  -- Check the objects first, then the morphisms.
  apply Functor.hext
  · intro X
    exact Prod.eta _
  · intro X Y f
    apply heq_of_eq
    apply Prod.hom_ext <;> rfl

-- Lean definition: product of functors.
/-- The product `U × V` of two functors. -/
def functorProd
    {B B' C C' : Type u}
    [Category.{v} B]
    [Category.{v} B']
    [Category.{v} C]
    [Category.{v} C']
    (U : B ⥤ B')
    (V : C ⥤ C') :
    B × C ⥤ B' × C' :=
  U.prod V

-- Lean proof of Proposition 2.18 (necessity).
-- Mac Lane, II.3, Proposition 1.
-- `bifunctor_comm` proves the necessity of condition (4) for a bifunctor `S`.
-- `bifunctor_of_families` builds `S` from families that satisfy it.
/-- Proposition 1 (commutativity condition) for a bifunctor `S : B × C ⥤ D`. -/
theorem bifunctor_comm
    {B C D : Type u}
    [Category.{v} B]
    [Category.{v} C]
    [Category.{v} D]
    (S : B × C ⥤ D)
    {b b' : B}
    {c c' : C}
    (f : b ⟶ b')
    (g : c ⟶ c') :
    S.map (Prod.mkHom f (𝟙 c)) ≫ S.map (Prod.mkHom (𝟙 b') g) =
      S.map (Prod.mkHom (𝟙 b) g) ≫ S.map (Prod.mkHom f (𝟙 c')) := by
  -- Both sides equal `Prod.mkHom f g` by the universal property of products.
  have h : Prod.mkHom f (𝟙 c) ≫ Prod.mkHom (𝟙 b') g =
      Prod.mkHom (𝟙 b) g ≫ Prod.mkHom f (𝟙 c') := by
    apply Prod.hom_ext
    · calc f ≫ 𝟙 b' = f := Category.comp_id f
        _ = 𝟙 b ≫ f := (Category.id_comp f).symm
    · calc 𝟙 c ≫ g = g := Category.id_comp g
        _ = g ≫ 𝟙 c' := (Category.comp_id g).symm
  rw [← S.map_comp, ← S.map_comp, h]

/-- The morphism `(L c).obj b ⟶ (L c').obj b` induced by `g : c ⟶ c'`. -/
private noncomputable def bifunctorAlpha
    {B C D : Type u}
    [Category.{v} B]
    [Category.{v} C]
    [Category.{v} D]
    (L : C → (B ⥤ D))
    (M : B → (C ⥤ D))
    (hobj : ∀ (b : B) (c : C), (L c).obj b = (M b).obj c)
    {c c' : C}
    (g : c ⟶ c')
    (b : B) :
    (L c).obj b ⟶ (L c').obj b :=
  eqToHom (hobj b c) ≫ (M b).map g ≫ eqToHom (hobj b c').symm

/-- These morphisms compose: the construction is functorial in `g`. -/
private lemma bifunctorAlpha_comp
    {B C D : Type u}
    [Category.{v} B]
    [Category.{v} C]
    [Category.{v} D]
    (L : C → (B ⥤ D))
    (M : B → (C ⥤ D))
    (hobj : ∀ (b : B) (c : C), (L c).obj b = (M b).obj c)
    {c c' c'' : C}
    (g : c ⟶ c')
    (g' : c' ⟶ c'')
    (b : B) :
    bifunctorAlpha L M hobj g b ≫ bifunctorAlpha L M hobj g' b =
      bifunctorAlpha L M hobj (g ≫ g') b := by
  -- Expand the definition and use associativity and functoriality of `map`.
  simp [bifunctorAlpha, Category.assoc, CategoryTheory.Functor.map_comp]

/-- Build the bifunctor `B × C ⥤ D` from the compatible families. -/
private noncomputable def bifunctorAux
    {B C D : Type u}
    [Category.{v} B]
    [Category.{v} C]
    [Category.{v} D]
    (L : C → (B ⥤ D))
    (M : B → (C ⥤ D))
    (hobj : ∀ (b : B) (c : C), (L c).obj b = (M b).obj c)
    (hcomm : ∀ {b b' : B} {c c' : C} (f : b ⟶ b') (g : c ⟶ c'),
      (L c).map f ≫ bifunctorAlpha L M hobj g b'
        = bifunctorAlpha L M hobj g b ≫ (L c').map f) :
    B × C ⥤ D where
  obj X := (L X.2).obj X.1
  map {X Y} h := bifunctorAlpha L M hobj h.2 X.1 ≫ (L Y.2).map h.1
  map_id X := by
    simp [bifunctorAlpha]
  map_comp {X Y Z} h k := by
    dsimp
    rw [CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    -- Move the middle square past the first factor with `hcomm`.
    conv_rhs =>
      rw [← Category.assoc ((L Y.2).map h.1) (bifunctorAlpha L M hobj k.2 Y.1)
        ((L Z.2).map k.1)]
      rw [hcomm h.1 k.2]
      rw [Category.assoc]
    -- Finish with associativity and `bifunctorAlpha_comp`.
    rw [← Category.assoc (bifunctorAlpha L M hobj h.2 X.1)
      (bifunctorAlpha L M hobj k.2 X.1)
      (((L Z.2).map h.1) ≫ ((L Z.2).map k.1))]
    rw [← bifunctorAlpha_comp L M hobj h.2 k.2 X.1]

-- Lean proof of Proposition 2.18 (converse).
/-- Proposition 1, converse direction: families `L_c` and `M_b` with compatible
objects and satisfying condition (4) define a bifunctor with the given
restrictions. -/
theorem bifunctor_of_families
    {B C D : Type u}
    [Category.{v} B]
    [Category.{v} C]
    [Category.{v} D]
    (L : C → (B ⥤ D))
    (M : B → (C ⥤ D))
    (hobj : ∀ (b : B) (c : C), (L c).obj b = (M b).obj c)
    (hcomm : ∀ {b b' : B} {c c' : C} (f : b ⟶ b') (g : c ⟶ c'),
      (L c).map f ≫ eqToHom (hobj b' c) ≫ (M b').map g
        ≫ eqToHom (hobj b' c').symm
        = eqToHom (hobj b c) ≫ (M b).map g
          ≫ eqToHom (hobj b c').symm ≫ (L c').map f) :
    ∃ S : B × C ⥤ D,
      (∀ c, CategoryTheory.Functor.comp (CategoryTheory.Prod.sectL B c) S = L c) ∧
      (∀ b, CategoryTheory.Functor.comp (CategoryTheory.Prod.sectR b C) S = M b) := by
  -- Rewrite `hcomm` in terms of `bifunctorAlpha`.
  have hc : ∀ {b b' : B} {c c' : C} (f : b ⟶ b') (g : c ⟶ c'),
      (L c).map f ≫ bifunctorAlpha L M hobj g b'
        = bifunctorAlpha L M hobj g b ≫ (L c').map f := by
    intro b b' c c' f g
    simpa [bifunctorAlpha] using hcomm f g
  refine ⟨bifunctorAux L M hobj hc, ?_, ?_⟩
  -- Restriction to the first variable is `L`.
  · intro c
    apply Functor.hext
    · intro b
      rfl
    · intro b b' f
      apply heq_of_eq
      dsimp [bifunctorAux, bifunctorAlpha, CategoryTheory.Prod.sectL]
      simp
  -- Restriction to the second variable is `M`.
  · intro b
    apply Functor.hext
    · intro c
      exact hobj b c
    · intro c c' g
      dsimp [bifunctorAux, bifunctorAlpha, CategoryTheory.Prod.sectR]
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact (conj_eqToHom_iff_heq _ _ (hobj b c) (hobj b c')).mp rfl

-- Lean proof of Proposition 2.22 (naturality in each variable).
-- Mac Lane, II.3, Proposition 2: the converse direction is checked by
-- `natTrans_natural_left` and `natTrans_natural_right` below.
/-- Proposition 2: naturality in each variable gives a natural transformation
of bifunctors. -/
def bifunctorNatTrans
    {B C D : Type u}
    [Category.{v} B]
    [Category.{v} C]
    [Category.{v} D]
    {S S' : B × C ⥤ D}
    (α : ∀ (b : B) (c : C), S.obj (b, c) ⟶ S'.obj (b, c))
    (h_b : ∀ (c : C) {b b' : B} (f : b ⟶ b'),
      S.map (Prod.mkHom f (𝟙 c)) ≫ α b' c =
        α b c ≫ S'.map (Prod.mkHom f (𝟙 c)))
    (h_c : ∀ (b : B) {c c' : C} (g : c ⟶ c'),
      S.map (Prod.mkHom (𝟙 b) g) ≫ α b c' =
        α b c ≫ S'.map (Prod.mkHom (𝟙 b) g)) :
    S ⟶ S' where
  app X := α X.1 X.2
  naturality {X Y} f := by
    -- Factor `f` through its two components.
    have hfac : Prod.mkHom f.1 (𝟙 X.2) ≫ Prod.mkHom (𝟙 Y.1) f.2 = f := by
      apply Prod.hom_ext
      · exact Category.comp_id f.1
      · exact Category.id_comp f.2
    -- Rewrite `S.map f` and `S'.map f` using this factorization.
    have hS : S.map f = S.map (Prod.mkHom f.1 (𝟙 X.2)) ≫
        S.map (Prod.mkHom (𝟙 Y.1) f.2) := by
      rw [← S.map_comp, hfac]
    have hS' : S'.map f = S'.map (Prod.mkHom f.1 (𝟙 X.2)) ≫
        S'.map (Prod.mkHom (𝟙 Y.1) f.2) := by
      rw [← S'.map_comp, hfac]
    -- Apply naturality in both variables.
    rw [hS, Category.assoc, h_c Y.1 f.2, ← Category.assoc, h_b X.2 f.1,
      Category.assoc, ← hS']

-- Lean proof of Proposition 2.22 (naturality in each variable).
/-- Naturality in the first variable of a natural transformation of
bifunctors. -/
theorem natTrans_natural_left
    {B C D : Type u}
    [Category.{v} B]
    [Category.{v} C]
    [Category.{v} D]
    {S S' : B × C ⥤ D}
    (α : S ⟶ S')
    (c : C)
    {b b' : B}
    (f : b ⟶ b') :
    S.map (Prod.mkHom f (𝟙 c)) ≫ α.app (b', c) =
      α.app (b, c) ≫ S'.map (Prod.mkHom f (𝟙 c)) :=
  α.naturality (Prod.mkHom f (𝟙 c))

-- Lean proof of Proposition 2.22 (naturality in each variable).
/-- Naturality in the second variable of a natural transformation of
bifunctors. -/
theorem natTrans_natural_right
    {B C D : Type u}
    [Category.{v} B]
    [Category.{v} C]
    [Category.{v} D]
    {S S' : B × C ⥤ D}
    (α : S ⟶ S')
    (b : B)
    {c c' : C}
    (g : c ⟶ c') :
    S.map (Prod.mkHom (𝟙 b) g) ≫ α.app (b, c') =
      α.app (b, c) ≫ S'.map (Prod.mkHom (𝟙 b) g) :=
  α.naturality (Prod.mkHom (𝟙 b) g)

-- Lean proof of Proposition 2.21 (opposite of a product).
-- Mac Lane states an isomorphism `(B × C)^op ≅ B^op × C^op`; Mathlib
-- provides this equivalence of categories.
/-- The opposite of a product is equivalent to the product of the opposites. -/
def productOpEquivalence
    (B C : Type u)
    [Category.{v} B]
    [Category.{v} C] :
    (B × C)ᵒᵖ ≌ Bᵒᵖ × Cᵒᵖ :=
  CategoryTheory.prodOpEquiv B C

end CategoriesBook.Ch2
