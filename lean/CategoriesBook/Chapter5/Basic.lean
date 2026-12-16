import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Subobject.WellPowered
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Categories for the Working Mathematician - Chapter V, Lean companion

Each declaration here matches a Lean tag in the LaTeX chapter: the
definitions and the main theorems and propositions on limits.
-/

namespace CategoriesBook.Ch5

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 1. Creation of limits -/

-- Lean definition: small-complete category (Definition 5.1).
/-- A category is small-complete when every small diagram in it has a limit. -/
def SmallComplete
    (C : Type u)
    [Category.{v} C] :
    Prop :=
  HasLimits C

-- Lean definition: creates limits (Definition 5.4).
/-- A functor `V : A -> X` creates limits for a diagram `F : J -> A` when
every limiting cone of `F` composed with `V` lifts uniquely to a limiting cone
of `F`. -/
def CreatesLimitsFor
    {A X : Type u}
    [Category.{v} A]
    [Category.{v} X]
    {J : Type u}
    [Category.{v} J]
    (F : Functor J A)
    (V : Functor A X) :=
  -- Mathlib's `CreatesLimit` is the same notion.
  CategoryTheory.CreatesLimit F V

-- Lean proof of Theorem 5.2 (completeness of sets).
/-- Theorem 1 (Completeness of Set): the category of types has all small limits. -/
theorem set_complete :
    SmallComplete (Type u) := by
  -- Unfold the definition to the universe level expected by Mathlib.
  change HasLimitsOfSize.{u, u} (Type u)
  -- Mathlib already knows that `Type u` has small limits.
  infer_instance

-- Lean proof of Theorem 5.5 (the forgetful functor from groups creates limits).
/-- Theorem 3: the forgetful functor from groups to types creates limits. -/
@[instance_reducible]
noncomputable
def grp_forget_creates_limits :
    CategoryTheory.CreatesLimits (forget GrpCat.{u}) := by
  -- Mathlib proves this instance directly.
  infer_instance

/-! ## 2. Limits by products and equalizers -/

-- Lean proof of Theorem 5.8 (limits from products and equalizers).
/-- Theorem 1: a category with products and equalizers has all small limits. -/
theorem limits_from_products_and_equalizers
    {C : Type u}
    [Category.{v} C]
    [HasProducts.{w} C]
    [HasEqualizers C] :
    HasLimitsOfSize.{w, w} C :=
  -- Products give the shapes and equalizers enforce the compatibility laws.
  CategoryTheory.Limits.has_limits_of_hasEqualizers_and_products

-- Lean proof of Corollary 5.10 (finite limits from products and equalizers).
/-- Corollary 1: a category with finite products and equalizers has all finite
limits. -/
theorem finite_limits_from_products_and_equalizers
    {C : Type u}
    [Category.{v} C]
    [HasFiniteProducts C]
    [HasEqualizers C] :
    HasFiniteLimits C :=
  -- The same construction works with finite products.
  CategoryTheory.Limits.hasFiniteLimits_of_hasEqualizers_and_finite_products

-- Lean proof of Proposition 5.12 (a small-complete small category is a preorder).
/-- Proposition 3 (Freyd): a small-complete small category is a preorder
(the greatest-lower-bound part is the product part of `HasLimits C`). -/
theorem small_complete_is_thin
    {C : Type u}
    [SmallCategory C]
    [HasLimits C] :
    Quiver.IsThin C := by
  -- Mathlib derives the thinness instance from completeness.
  infer_instance

/-! ## 3. Limits with parameters -/

-- Lean proof of Corollary 5.14 (small-complete functor categories).
/-- Corollary of Theorem 1: if `X` is small-complete, so is every functor
category `P -> X`; limits are computed pointwise. -/
theorem functor_category_smallComplete
    {X : Type u}
    [Category.{v} X]
    {P : Type v}
    [Category.{v} P]
    (hX : SmallComplete X) :
    SmallComplete (Functor P X) := by
  -- Unpack the hypothesis into Mathlib's `HasLimits`.
  have : HasLimits X := hX
  -- Move to the universe level required by the functor category instance.
  change HasLimitsOfSize.{v, v} (Functor P X)
  infer_instance

-- Lean proof of Theorem 5.13 (limits with parameters).
/-- Theorem 1 (limits with parameters): if each evaluation `E_p S` has a limit
cone `L p`, then stitching these cones together gives a limit cone for `S` in
the functor category. -/
def limits_with_parameters
    {X : Type u}
    [Category.{v} X]
    {P : Type v}
    [Category.{v} P]
    {J : Type v}
    [Category.{v} J]
    (S : Functor J (Functor P X))
    (L : ∀ p : P, LimitCone (S.flip.obj p)) :
    IsLimit (combineCones S L) :=
  -- Mathlib builds the limit from the family of pointwise limit cones.
  combinedIsLimit S L

/-! ## 4. Preservation of limits -/

-- Lean definition: continuous functor (Definition 5.16).
/-- A continuous functor preserves all small limits. -/
def ContinuousFunctor
    {C : Type u}
    [Category.{v} C]
    {D : Type u}
    [Category.{v} D]
    (H : Functor C D) :
    Prop :=
  -- `PreservesLimits` is Mathlib's name for continuity.
  PreservesLimits H

-- Lean proof of Theorem 5.17 (hom-functors preserve limits).
/-- Theorem 1: each covariant hom-functor `C(c, -)` preserves all limits. -/
theorem hom_functor_preserves_limits
    {C : Type u}
    [Category.{v} C]
    (c : C) :
    PreservesLimits (coyoneda.obj (op c) : Functor C (Type v)) := by
  -- Work at the universe level where `C` is small.
  change PreservesLimitsOfSize.{v, v} (coyoneda.obj (op c))
  -- Mathlib has the instance for representable functors.
  infer_instance

-- Lean proof of Theorem 5.18 (preservation from creation).
/-- Theorem 2: if `V` creates the limits of `F` and `F` composed with `V` has
a limit, then `V` preserves the limit of `F`. -/
theorem preserves_limit_of_creates
    {A X : Type u}
    [Category.{v} A]
    [Category.{v} X]
    {J : Type u}
    [Category.{v} J]
    {F : Functor J A}
    {V : Functor A X}
    [CreatesLimit F V]
    [HasLimit (Functor.comp F V)] :
    PreservesLimit F V :=
  -- A created limit is preserved by the creating functor.
  CategoryTheory.preservesLimit_of_createsLimit_and_hasLimit F V

-- Lean definition: projective object (Definition 5.19).
/-- An object `p` is projective when every arrow from `p` factors through
every epi. -/
def IsProjective
    {C : Type u}
    [Category.{v} C]
    (p : C) :
    Prop :=
  -- For every epi `g : b -> c`, every arrow `p -> c` lifts to `b`.
  forall {b c : C} (g : Quiver.Hom b c) [Epi g] (h : Quiver.Hom p c),
    exists (h' : Quiver.Hom p b), CategoryStruct.comp h' g = h

-- Lean definition: injective object (Definition 5.20).
/-- An object `q` is injective when every arrow to `q` factors through
every mono. -/
def IsInjective
    {C : Type u}
    [Category.{v} C]
    (q : C) :
    Prop :=
  -- For every mono `m : a -> b`, every arrow `a -> q` extends to `b`.
  forall {a b : C} (m : Quiver.Hom a b) [Mono m] (h : Quiver.Hom a q),
    exists (h' : Quiver.Hom b q), CategoryStruct.comp m h' = h

/-! ## 5. Adjoints on limits -/

-- Lean proof of Theorem 5.21 (right adjoints preserve limits).
/-- Theorem 1: a right adjoint preserves limits. -/
theorem right_adjoint_preserves_limits
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    {F : Functor C D}
    {G : Functor D C}
    (adj : Adjunction F G) :
    PreservesLimits G := by
  -- Reduce to preservation at the universe level of the categories.
  change PreservesLimitsOfSize.{v, v} G
  -- This is Mathlib's adjunction instance.
  exact adj.rightAdjoint_preservesLimits

-- Lean proof of Theorem 5.21 (cone form).
/-- Theorem 1, cone form: a right adjoint sends limiting cones to limiting
cones. -/
noncomputable
def right_adjoint_preserves_limit_cone
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    {F : Functor C D}
    {G : Functor D C}
    (adj : Adjunction F G)
    {J : Type v}
    [Category.{v} J]
    {T : Functor J D}
    (tau : Cone T)
    (h : IsLimit tau) :
    IsLimit (G.mapCone tau) := by
  -- The theorem above gives the preservation instance needed here.
  haveI : PreservesLimits G := right_adjoint_preserves_limits adj
  exact isLimitOfPreserves G h

/-! ## 6. Freyd's adjoint functor theorem -/

-- Lean definition: solution set condition (Definition 5.24).
/-- The solution set condition for a functor `G : D -> C`: for every object `A`
of `C`, a small family of arrows `A -> G(B_i)` such that every arrow
`A -> G(X)` factors through one of them. -/
def SolutionSetCondition
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    (G : Functor D C) :
    Prop :=
  -- This is Mathlib's solution set condition, at universe level `v`.
  CategoryTheory.SolutionSetCondition.{v} G

-- Lean proof of Theorem 5.25 (Freyd adjoint functor theorem).
/-- Theorem 2 (Freyd adjoint functor theorem): if `D` is small-complete with
small hom-sets, then `G : D -> C` has a left adjoint if and only if it preserves
all small limits and satisfies the solution set condition. -/
theorem freyd_adjoint_functor_theorem
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [HasLimits D]
    [LocallySmall.{v} D]
    (G : Functor D C) :
    G.IsRightAdjoint ↔ PreservesLimits G ∧ SolutionSetCondition G := by
  constructor
  · -- Forward direction: a right adjoint preserves limits and satisfies the
    -- solution set condition.
    intro h
    exact ⟨inferInstance,
      CategoryTheory.solutionSetCondition_of_isRightAdjoint G⟩
  · -- Backward direction: preservation and the solution set condition give
    -- the right adjoint.
    rintro ⟨hP, hS⟩
    exact CategoryTheory.isRightAdjoint_of_preservesLimits_of_solutionSetCondition
      G hS

/-! ## 7. Subobjects and generators -/

-- Lean definition: generator (Definition 5.33).
/-- Definition (generator): an object `S` generates a category when two
parallel arrows that agree after every arrow from `S` are equal. -/
def IsGenerator
    {C : Type u}
    [Category.{v} C]
    (S : C) :
    Prop :=
  -- If `f ≠ g`, some arrow `S -> X` separates them.
  forall {X Y : C} (f g : Quiver.Hom X Y), Not (f = g) ->
    exists (h : Quiver.Hom S X),
      Not (CategoryStruct.comp h f = CategoryStruct.comp h g)

-- Lean definition: cogenerator (Definition 5.34).
/-- Definition (cogenerator): an object `Q` cogenerates a category when two
parallel arrows that agree before every arrow to `Q` are equal. -/
def IsCogenerator
    {C : Type u}
    [Category.{v} C]
    (Q : C) :
    Prop :=
  -- If `f ≠ g`, some arrow `Y -> Q` separates them.
  forall {X Y : C} (f g : Quiver.Hom X Y), Not (f = g) ->
    exists (h : Quiver.Hom Y Q),
      Not (CategoryStruct.comp f h = CategoryStruct.comp g h)

-- Lean proof of Remark 5.35 (generator is separator).
/-- The Mac Lane notion of generator is Mathlib's separator. -/
theorem isGenerator_iff_isSeparator
    {C : Type u}
    [Category.{v} C]
    (S : C) :
    Iff (IsGenerator S) (IsSeparator S) := by
  -- Expand Mathlib's separator definition.
  rw [isSeparator_def]
  -- Build both implications by contradiction.
  exact Iff.intro
    -- Generator implies separator: choose the arrow that separates `f ≠ g`.
    (fun h X Y f g hfg =>
      Classical.byContradiction fun hne =>
        Exists.elim (h f g hne) fun k hk => hk (hfg k))
    -- Separator implies generator: a separating arrow cannot miss `f ≠ g`.
    (fun h X Y f g hne =>
      Classical.byContradiction fun hmiss =>
        hne (h f g fun k =>
          Classical.byContradiction fun hk => hmiss (Exists.intro k hk)))

-- Lean proof of Remark 5.35 (cogenerator is coseparator).
/-- The Mac Lane notion of cogenerator is Mathlib's coseparator. -/
theorem isCogenerator_iff_isCoseparator
    {C : Type u}
    [Category.{v} C]
    (Q : C) :
    Iff (IsCogenerator Q) (IsCoseparator Q) := by
  -- Expand Mathlib's coseparator definition.
  rw [isCoseparator_def]
  -- Build both implications by contradiction.
  exact Iff.intro
    -- Cogenerator implies coseparator: choose the arrow that separates `f ≠ g`.
    (fun h X Y f g hfg =>
      Classical.byContradiction fun hne =>
        Exists.elim (h f g hne) fun k hk => hk (hfg k))
    -- Coseparator implies cogenerator: a separating arrow cannot miss `f ≠ g`.
    (fun h X Y f g hne =>
      Classical.byContradiction fun hmiss =>
        hne (h f g fun k =>
          Classical.byContradiction fun hk => hmiss (Exists.intro k hk)))

-- Lean proof of Lemma 5.32 (pullbacks of monics are monic).
/-- Lemma: pullbacks of monics are monic (here the projection of the
pullback). -/
theorem mono_pullback_fst
    {C : Type u}
    [Category.{v} C]
    {X Y Z : C}
    {f : Quiver.Hom X Z}
    {g : Quiver.Hom Y Z}
    [HasPullback f g]
    [Mono g] :
    Mono (pullback.fst f g) :=
  -- Mathlib has this instance for the first pullback projection.
  inferInstance

-- Lean definition: spanning arrow (Definition 5.36).
/-- Definition: an arrow `f : x -> G a` spans `a` when it does not factor
through the image under `G` of a proper monomorphism into `a`. -/
def Spans
    {A X : Type u}
    [Category.{v} A]
    [Category.{v} X]
    (G : Functor A X)
    {x : X}
    {a : A}
    (f : Quiver.Hom x (G.obj a)) :
    Prop :=
  -- No proper mono `u : s -> a` can carry `f` through `G`.
  forall (s : A) (u : Quiver.Hom s a), Mono u -> Not (IsIso u) ->
    Not (exists (h : Quiver.Hom x (G.obj s)),
      CategoryStruct.comp h (G.map u) = f)

/-! ## 8. The special adjoint functor theorem -/

-- Lean definition: well-powered category (Definition 5.31).
/-- A category is well-powered when the subobjects of each object form a small
set. -/
def WellPoweredCategory
    (C : Type u)
    [Category.{v} C]
    [LocallySmall.{v} C] :
    Prop :=
  -- Mathlib's `WellPowered` needs small hom-sets, so `LocallySmall` is a
  -- binder of this definition.
  WellPowered.{v} C

-- Lean proof of Theorem 5.39 (special initial-object theorem).
/-- Theorem 1 (special initial-object theorem): a small-complete category with
small hom-sets and a small cogenerating set has an initial object. -/
theorem special_initial_object_theorem
    {C : Type u}
    [Category.{v} C]
    [LocallySmall.{v} C]
    [WellPowered.{v} C]
    [HasLimits C]
    {P : ObjectProperty C}
    [ObjectProperty.Small.{v} P]
    (hP : P.IsCoseparating) :
    HasInitial C :=
  -- The coseparating family supplies the initial object.
  CategoryTheory.hasInitial_of_isCoseparating hP

-- Lean proof of Theorem 5.41 (special adjoint functor theorem).
/-- Theorem 2 (special adjoint functor theorem): a functor from a small-complete,
well-powered category with small hom-sets and a small cogenerating set has a
left adjoint exactly when it preserves small limits. -/
theorem special_adjoint_functor_theorem
    {A X : Type u}
    [Category.{v} A]
    [Category.{v} X]
    [HasLimits A]
    [LocallySmall.{v} A]
    [LocallySmall.{v} X]
    [WellPowered.{v} A]
    {P : ObjectProperty A}
    [ObjectProperty.Small.{v} P]
    (hP : P.IsCoseparating)
    (G : Functor A X) :
    G.IsRightAdjoint ↔ PreservesLimits G := by
  constructor
  · -- A right adjoint automatically preserves limits.
    intro h
    infer_instance
  · -- The special adjoint functor theorem supplies the right adjoint.
    intro h
    exact
      CategoryTheory.isRightAdjoint_of_preservesLimits_of_isCoseparating hP G

/-! ## 9. Adjoints in topology -/

-- Lean proof: the forgetful functor Top -> Set has a left adjoint (discrete topology).
/-- The forgetful functor `Top -> Set` has a left adjoint, the discrete
topology. -/
theorem top_forget_has_left_adjoint :
    (forget TopCat.{u}).IsRightAdjoint :=
  -- Mathlib provides the discrete topology adjunction.
  inferInstance

-- Lean proof: the forgetful functor Top -> Set has a right adjoint (indiscrete topology).
/-- The forgetful functor `Top -> Set` has a right adjoint, the indiscrete
topology. -/
theorem top_forget_has_right_adjoint :
    (forget TopCat.{u}).IsLeftAdjoint :=
  -- Mathlib provides the indiscrete topology adjunction.
  inferInstance

-- Lean proof: the category Top is complete.
/-- The category of topological spaces is complete. -/
theorem top_complete :
    HasLimits TopCat.{u} :=
  -- Mathlib has the limit instance for `TopCat`.
  inferInstance

end CategoriesBook.Ch5
