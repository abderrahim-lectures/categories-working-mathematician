import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Categories for the Working Mathematician — Chapter IX, Lean companion

Each declaration matches a `\lean{...}` tag in the LaTeX chapter. One
divergence from Mac Lane's text is recorded in a comment: the theorem on the
forgetful functor of groups proves preservation of filtered colimits (creation
is not formalized).
-/

noncomputable section

namespace CategoriesBook.Ch9

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u₁ v₁ u₂ v₂

/-! ## 1. Filtered limits -/

-- Lean definition: directed preorder (Definition 9.1.1).
/-- A preorder is directed when every pair of elements has an upper bound. -/
abbrev DirectedPreorder
    (P : Type u)
    [Preorder P] :
    Prop :=
  IsDirectedOrder P

-- Lean definition: filtered category (Definition 9.1.2).
/-- A category is filtered when Mac Lane's conditions (a), (b) and
non-emptiness hold. -/
abbrev Filtered
    (C : Type u)
    [Category.{v} C] :
    Prop :=
  CategoryTheory.IsFiltered C

-- Lean proof of Proposition 9.1.2.
/-- Every nonempty directed preorder, viewed as a category, is filtered. -/
theorem filtered_of_directed_preorder
    (P : Type u)
    [Preorder P]
    [DirectedPreorder P]
    [Nonempty P] :
    Filtered P :=
  -- Mathlib supplies this instance.
  inferInstance

-- Lean proof of Proposition 9.1.3.
/-- Every finite diagram in a filtered category admits a cocone. -/
theorem finite_diagram_cocone
    {C : Type u}
    [Category.{v} C]
    [CategoryTheory.IsFiltered C]
    {J : Type w}
    [SmallCategory J]
    [FinCategory J]
    (F : J ⥤ C) :
    Nonempty (Cocone F) :=
  -- Use the cocone constructed by Mathlib for filtered categories.
  CategoryTheory.IsFiltered.cocone_nonempty F

-- Lean proof of Proposition 9.1.5.
/-- The forgetful functor on groups preserves filtered colimits.

Mac Lane states that it creates filtered colimits. This declaration proves the
preservation half; creation is not formalized here. -/
theorem forget_grp_preserves_filtered_colimits :
    PreservesFilteredColimits (forget GrpCat.{u}) :=
  -- Mathlib supplies this instance.
  inferInstance

/-! ## 2. Interchange of limits -/

-- Lean definition: canonical interchange arrow (Definition 9.2.1).
/-- The canonical arrow `colim_j lim_p F(p, j) ⟶ lim_p colim_j F(p, j)`. -/
def interchangeMap
    {P J : Type u}
    [Category.{v} P]
    [Category.{v} J]
    {X : Type w}
    [Category.{v₁} X]
    [HasLimitsOfShape P X]
    [HasColimitsOfShape J X]
    (F : P × J ⥤ X) :
    colimit (Functor.curry.obj (CategoryTheory.Prod.swap J P ⋙ F) ⋙ lim) ⟶
      limit (Functor.curry.obj F ⋙ colim) :=
  -- This is Mathlib's canonical comparison map.
  colimitLimitToLimitColimit F

-- Lean proof of Theorem 9.2.2.
/-- Finite limits commute with filtered colimits in `Set`. -/
theorem filtered_colimit_commutes_finite_limit
    {P : Type u}
    [SmallCategory P]
    [FinCategory P]
    {J : Type u}
    [Category.{u} J]
    [IsFiltered J]
    (F : P × J ⥤ Type u) :
    IsIso (colimitLimitToLimitColimit F) :=
  -- Mathlib supplies this instance.
  inferInstance

/-! ## 3. Final functors -/

-- Lean definition: final functor (Definition 9.3.1).
/-- A functor is final when every comma category `(k ↓ L)` is nonempty and
connected. -/
abbrev IsFinal
    {J : Type u}
    [Category.{v} J]
    {J' : Type u₁}
    [Category.{v₁} J']
    (L : J' ⥤ J) :
    Prop :=
  CategoryTheory.Functor.Final L

-- Lean proof of Theorem 9.3.2 (existence of the colimit).
/-- A final functor reflects the existence of colimits. -/
theorem final_colimit_exists
    {J : Type u}
    [Category.{v} J]
    {J' : Type u₁}
    [Category.{v₁} J']
    {X : Type w}
    [Category.{v₂} X]
    (L : J' ⥤ J)
    [CategoryTheory.Functor.Final L]
    (F : J ⥤ X)
    [HasColimit (L ⋙ F)] :
    HasColimit F :=
  -- Pull a colimit back along the final functor `L`.
  CategoryTheory.Functor.Final.hasColimit_of_comp L (G := F)

-- Lean proof of Theorem 9.3.2 (comparison isomorphism).
/-- The canonical map from the colimit over `L` to the colimit is an
isomorphism. -/
def final_colimit_iso
    {J : Type u}
    [Category.{v} J]
    {J' : Type u₁}
    [Category.{v₁} J']
    {X : Type w}
    [Category.{v₂} X]
    (L : J' ⥤ J)
    [CategoryTheory.Functor.Final L]
    (F : J ⥤ X)
    [HasColimit F] :
    colimit (L ⋙ F) ≅ colimit F :=
  -- This is the comparison isomorphism from Mathlib.
  CategoryTheory.Functor.Final.colimitIso L F

-- Lean code for Exercise 9.3.2.
/-- A composite of final functors is final. -/
theorem final_comp
    {J : Type u}
    [Category.{v} J]
    {J' : Type u₁}
    [Category.{v₁} J']
    {J'' : Type u₂}
    [Category.{v₂} J'']
    (L : J' ⥤ J)
    (M : J'' ⥤ J')
    [CategoryTheory.Functor.Final L]
    [CategoryTheory.Functor.Final M] :
    CategoryTheory.Functor.Final (M ⋙ L) :=
  -- Apply the composition lemma with `M` first and then `L`.
  CategoryTheory.Functor.final_comp M L

/-! ## 4. Diagonal naturality -/

-- Lean definition: dinatural transformation (Definition 9.4.1).
/-- A dinatural transformation between two bifunctors `Cᵒᵖ ⥤ C ⥤ D`. -/
structure DinaturalTransformation
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S T : Cᵒᵖ ⥤ C ⥤ D) where
  /-- The component at an object `c`. -/
  app
      (c : C) :
      (S.obj (op c)).obj c ⟶ (T.obj (op c)).obj c
  /-- The hexagon condition for every arrow `f : a ⟶ b`. -/
  dinaturality
      {a b : C}
      (f : a ⟶ b) :
      ((S.map f.op).app a ≫ app a) ≫ (T.obj (op a)).map f =
        ((S.obj (op b)).map f ≫ app b) ≫ (T.map f.op).app b

-- Lean proof of Lemma 9.4.2.
/-- The diagonal components of a natural transformation form a dinatural
transformation. -/
def dinaturalOfNatural
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    {S T : Cᵒᵖ ⥤ C ⥤ D}
    (τ : S ⟶ T) :
    DinaturalTransformation S T where
  -- Read the component of `τ` at `c`.
  app c := (τ.app (op c)).app c
  dinaturality {a b} f := by
    -- The naturality square of `τ` at `f.op`, evaluated at `b`.
    have hτ :
        (S.map f.op).app b ≫ (τ.app (op a)).app b =
          (τ.app (op b)).app b ≫ (T.map f.op).app b := by
      have h := congrArg (fun α : S.obj (op b) ⟶ T.obj (op a) => α.app b)
        (NatTrans.naturality τ f.op)
      rw [NatTrans.comp_app, NatTrans.comp_app] at h
      exact h
    -- Rewrite both sides with associativity and the naturality squares.
    calc
      ((S.map f.op).app a ≫ (τ.app (op a)).app a) ≫ (T.obj (op a)).map f
          = (S.map f.op).app a ≫
              ((τ.app (op a)).app a ≫ (T.obj (op a)).map f) := by
              rw [Category.assoc]
      _ = (S.map f.op).app a ≫
              ((S.obj (op a)).map f ≫ (τ.app (op a)).app b) := by
              rw [← NatTrans.naturality (τ.app (op a)) f]
      _ = ((S.map f.op).app a ≫ (S.obj (op a)).map f) ≫
              (τ.app (op a)).app b := by
              rw [Category.assoc]
      _ = ((S.obj (op b)).map f ≫ (S.map f.op).app b) ≫
              (τ.app (op a)).app b := by
              rw [← NatTrans.naturality (S.map f.op) f]
      _ = (S.obj (op b)).map f ≫
              ((S.map f.op).app b ≫ (τ.app (op a)).app b) := by
              rw [Category.assoc]
      _ = (S.obj (op b)).map f ≫
              ((τ.app (op b)).app b ≫ (T.map f.op).app b) := by
              rw [hτ]
      _ = ((S.obj (op b)).map f ≫ (τ.app (op b)).app b) ≫
              (T.map f.op).app b := by
              rw [← Category.assoc]

-- Lean definition: wedge from a constant object (Definition 9.4.3).
/-- A wedge from a constant object `e` to a bifunctor `S`, in Mac Lane's
sense. -/
def IsWedge
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    {e : D}
    (ω : ∀ c : C, e ⟶ (S.obj (op c)).obj c) :
    Prop :=
  -- The two ways around the square for every arrow `f : a ⟶ b` agree.
  ∀ {a b : C} (f : a ⟶ b),
    ω a ≫ (S.obj (op a)).map f = ω b ≫ (S.map f.op).app b

/-! ## 5. Ends -/

-- Lean definition: end (Definition 9.5.1).
/-- An end of `S` is a universal wedge from a constant object `e` to `S`. -/
def IsEnd
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    (e : D)
    (ω : ∀ c : C, e ⟶ (S.obj (op c)).obj c) :
    Prop :=
  IsWedge S ω ∧
    ∀ {x : D} (β : ∀ c : C, x ⟶ (S.obj (op c)).obj c),
      IsWedge S β → ∃! h : x ⟶ e, ∀ c : C, h ≫ ω c = β c

-- Lean proof: the end construction satisfies Definition 9.5.1.
/-- The multiequalizer construction of an end satisfies the universal
property. -/
theorem end_isEnd
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    [HasEnd S] :
    IsEnd S (end_ S) (end_.π S) := by
  -- The wedge condition gives the first part of the universal property.
  refine ⟨fun {a b} f => end_.condition S f, ?_⟩
  intro x β hβ
  -- Restate `hβ` with the indices explicit, as `end_.lift` expects.
  let hβ' : ∀ ⦃i j : C⦄ (g : i ⟶ j),
      β i ≫ (S.obj (op i)).map g = β j ≫ (S.map g.op).app j :=
    fun {_ _} g => hβ g
  -- The lift and its projection give the required universal arrow.
  refine ⟨end_.lift β hβ', end_.lift_π β hβ', ?_⟩
  intro h hh
  -- Two maps out of the end are equal if their components are equal.
  apply end_.hom_ext
  intro c
  exact (hh c).trans (end_.lift_π β hβ' c).symm

/-! ## 6. Coends -/

-- Lean definition: wedge to a constant object (Definition 9.6.1).
/-- A wedge from a bifunctor `S` to a constant object `e` (a cowedge). -/
def IsCowedge
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    {e : D}
    (ζ : ∀ c : C, (S.obj (op c)).obj c ⟶ e) :
    Prop :=
  -- The two ways around the square for every arrow `f : a ⟶ b` agree.
  ∀ {a b : C} (f : a ⟶ b),
    (S.map f.op).app a ≫ ζ a = (S.obj (op b)).map f ≫ ζ b

-- Lean definition: coend (Definition 9.6.2).
/-- A coend of `S` is a universal wedge from `S` to a constant object `e`. -/
def IsCoend
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    (e : D)
    (ζ : ∀ c : C, (S.obj (op c)).obj c ⟶ e) :
    Prop :=
  IsCowedge S ζ ∧
    ∀ {x : D} (β : ∀ c : C, (S.obj (op c)).obj c ⟶ x),
      IsCowedge S β → ∃! h : e ⟶ x, ∀ c : C, ζ c ≫ h = β c

-- Lean proof: the coend construction satisfies Definition 9.6.2.
/-- The multicoequalizer construction of a coend satisfies the universal
property. -/
theorem coend_isCoend
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    [HasCoend S] :
    IsCoend S (coend S) (coend.ι S) := by
  -- The cowedge condition gives the first part of the universal property.
  refine ⟨fun {a b} f => coend.condition S f, ?_⟩
  intro x β hβ
  -- Restate `hβ` with the indices explicit, as `coend.desc` expects.
  let hβ' : ∀ ⦃i j : C⦄ (g : i ⟶ j),
      (S.map g.op).app i ≫ β i = (S.obj (op j)).map g ≫ β j :=
    fun {_ _} g => hβ g
  -- The descent map and its projection give the universal arrow.
  refine ⟨coend.desc β hβ', coend.ι_desc β hβ', ?_⟩
  intro h hh
  -- Two maps into the coend are equal if their components are equal.
  apply coend.hom_ext
  intro c
  exact (hh c).trans (coend.ι_desc β hβ' c).symm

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
