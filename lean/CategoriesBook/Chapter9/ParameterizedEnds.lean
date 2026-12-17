import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Categories for the Working Mathematician — Chapter IX, Lean companion

Ends with parameters and iterated ends and limits.

Each declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

noncomputable section

namespace CategoriesBook.Ch9

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u₁ v₁ u₂ v₂

/-! ## 7. Ends with parameters -/

-- Lean proof of Proposition 9.7.1.
/-- A natural transformation `S ⟶ S'` induces a unique arrow between their
ends. -/
theorem end_induced_map
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    {S S' : Cᵒᵖ ⥤ C ⥤ D}
    [HasEnd S]
    [HasEnd S']
    (γ : S ⟶ S') :
    ∃! g : end_ S ⟶ end_ S',
      ∀ c : C, g ≫ end_.π S' c = end_.π S c ≫ (γ.app (op c)).app c := by
  -- `end_.map` supplies the candidate map and its compatibility.
  refine ⟨end_.map γ, fun c => end_.map_π γ c, ?_⟩
  intro g hg
  -- Uniqueness follows from the universal property of the end.
  apply end_.hom_ext
  intro c
  exact (hg c).trans (end_.map_π γ c).symm

-- Lean proof of Lemma 9.7.2.
/-- The end construction is compatible with composition of natural
transformations. -/
theorem end_induced_map_comp
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    {S S' S'' : Cᵒᵖ ⥤ C ⥤ D}
    [HasEnd S]
    [HasEnd S']
    [HasEnd S'']
    (γ : S ⟶ S')
    (γ' : S' ⟶ S'') :
    end_.map (γ ≫ γ') = end_.map γ ≫ end_.map γ' :=
  -- This is Mathlib's composition lemma, read in the other direction.
  (CategoryTheory.Limits.end_.map_comp γ γ').symm

-- Lean proof of Theorem 9.7.3 (the functor U).
/-- The parameter theorem for ends: if each `T(p, -, -)` has an end, then the
pointwise end defines a functor in the parameter `p`. -/
def parameterEndFunctor
    {P : Type u}
    [Category.{v} P]
    {C : Type w}
    [Category.{v₁} C]
    {X : Type u₂}
    [Category.{v₂} X]
    (T : P ⥤ Cᵒᵖ ⥤ C ⥤ X)
    [hT : ∀ p : P, HasEnd (T.obj p)] :
    P ⥤ X where
  -- On objects, take the end of the functor at `p`.
  obj p := end_ (T.obj p)
  -- On arrows, apply `end_.map` to the induced map of functors.
  map {p q} s := end_.map (T.map s)
  map_id p := by
    -- Use the functor laws of `T` and of the end construction.
    rw [T.map_id]
    exact @end_.map_id C _ X _ (T.obj p) (hT p)
  map_comp {p q r} s t := by
    -- Combine the composition laws for `T` and for the end construction.
    rw [T.map_comp]
    exact (@end_.map_comp C _ X _ (T.obj p) (hT p) (T.obj q) (hT q)
      (T.map s) (T.obj r) (hT r) (T.map t)).symm

-- Lean proof of Theorem 9.7.3 (naturality of the components).
/-- The components of the ending wedges are natural in the parameter. -/
theorem parameterEndFunctor_map_pi
    {P : Type u}
    [Category.{v} P]
    {C : Type w}
    [Category.{v₁} C]
    {X : Type u₂}
    [Category.{v₂} X]
    (T : P ⥤ Cᵒᵖ ⥤ C ⥤ X)
    [hT : ∀ p : P, HasEnd (T.obj p)]
    {p q : P}
    (s : p ⟶ q)
    (c : C) :
    (parameterEndFunctor T).map s ≫ end_.π (T.obj q) c =
      end_.π (T.obj p) c ≫ ((T.map s).app (op c)).app c := by
  -- This is the projection lemma for `end_.map`.
  exact @end_.map_π C _ X _ (T.obj p) (hT p) (T.obj q) (hT q) (T.map s) c

-- Lean proof of Theorem 9.7.3 (uniqueness of U).
/-- A functor with the same objects as `parameterEndFunctor` and natural
wedge components equals it. -/
theorem parameterEndFunctor_unique
    {P : Type u}
    [Category.{v} P]
    {C : Type w}
    [Category.{v₁} C]
    {X : Type u₂}
    [Category.{v₂} X]
    (T : P ⥤ Cᵒᵖ ⥤ C ⥤ X)
    [hT : ∀ p : P, HasEnd (T.obj p)]
    (U : P ⥤ X)
    (hobj : ∀ p : P, U.obj p = end_ (T.obj p))
    (hnat : ∀ {p q : P} (s : p ⟶ q) (c : C),
      U.map s ≫ eqToHom (hobj q) ≫ end_.π (T.obj q) c =
        eqToHom (hobj p) ≫ end_.π (T.obj p) c ≫
          ((T.map s).app (op c)).app c) :
    U = parameterEndFunctor T := by
  -- Compare the object maps, then the arrow maps.
  refine CategoryTheory.Functor.ext hobj ?_
  intro p q s
  -- Show the two arrow maps agree after transport along `hobj`.
  have h1 :
      U.map s ≫ eqToHom (hobj q) =
        eqToHom (hobj p) ≫ end_.map (T.map s) := by
    apply @end_.hom_ext C _ X _ (T.obj q) (hT q) _ _
    intro c
    rw [Category.assoc, Category.assoc]
    rw [hnat s c]
    rw [@end_.map_π C _ X _ (T.obj p) (hT p) (T.obj q) (hT q) (T.map s) c]
  -- A round trip through `hobj` is the identity.
  have h2 : eqToHom (hobj q) ≫ eqToHom (hobj q).symm = 𝟙 (U.obj q) := by
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  calc U.map s = U.map s ≫ 𝟙 (U.obj q) := (Category.comp_id _).symm
    _ = U.map s ≫ (eqToHom (hobj q) ≫ eqToHom (hobj q).symm) := by
        rw [h2]
    _ = (U.map s ≫ eqToHom (hobj q)) ≫ eqToHom (hobj q).symm := by
        rw [Category.assoc]
    _ = (eqToHom (hobj p) ≫ end_.map (T.map s)) ≫
          eqToHom (hobj q).symm := by
        rw [h1]
    _ = eqToHom (hobj p) ≫ end_.map (T.map s) ≫
          eqToHom (hobj q).symm := by
        rw [Category.assoc]
    _ = _ := rfl

/-! ## 8. Iterated ends and limits -/

-- Lean proof of the limit version of Proposition 9.8.1.
/-- The limit version of the Fubini isomorphism: the limit of the uncurried
bifunctor is the limit of the pointwise limits.

Mac Lane's proposition is for ends. The end version is not formalized here. -/
def double_limit_iso
    {P C : Type u}
    [Category.{v} P]
    [Category.{v} C]
    {X : Type w}
    [Category.{v₁} X]
    (F : P ⥤ C ⥤ X)
    [HasLimitsOfShape C X]
    [HasLimit (Functor.uncurry.obj F)]
    [HasLimit (F ⋙ lim)] :
    limit (Functor.uncurry.obj F) ≅ limit (F ⋙ lim) :=
  -- Mathlib provides the limit version of Fubini's isomorphism.
  CategoryTheory.Limits.limitUncurryIsoLimitCompLim F

end CategoriesBook.Ch9
