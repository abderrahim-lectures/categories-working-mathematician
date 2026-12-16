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

Each declaration here matches a `\lean{...}` tag in the LaTeX chapter: the
definitions and the main theorems and propositions on limits.
-/

namespace CategoriesBook.Ch5

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 1. Creation of limits -/

/-- A category is small-complete when every small diagram in it has a limit. -/
def SmallComplete (C : Type u) [Category.{v} C] : Prop :=
  HasLimits C

/-- A functor `V : A -> X` creates limits for a diagram `F : J -> A` when
every limiting cone of `F` composed with `V` lifts uniquely to a limiting cone
of `F`. -/
def CreatesLimitsFor {A X : Type u} [Category.{v} A] [Category.{v} X]
    {J : Type u} [Category.{v} J] (F : Functor J A) (V : Functor A X) :=
  CategoryTheory.CreatesLimit F V

/-- Theorem 1 (Completeness of Set): the category of types has all small limits. -/
theorem set_complete : SmallComplete (Type u) := by
  change HasLimitsOfSize.{u, u} (Type u)
  infer_instance

/-- Theorem 3: the forgetful functor from groups to types creates limits. -/
@[instance_reducible]
noncomputable
def grp_forget_creates_limits :
    CategoryTheory.CreatesLimits (forget GrpCat.{u}) := by
  infer_instance

/-! ## 2. Limits by products and equalizers -/

/-- Theorem 1: a category with products and equalizers has all small limits. -/
theorem limits_from_products_and_equalizers {C : Type u} [Category.{v} C]
    [HasProducts.{w} C] [HasEqualizers C] : HasLimitsOfSize.{w, w} C :=
  CategoryTheory.Limits.has_limits_of_hasEqualizers_and_products

/-- Corollary 1: a category with finite products and equalizers has all finite limits. -/
theorem finite_limits_from_products_and_equalizers {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] [HasEqualizers C] : HasFiniteLimits C :=
  CategoryTheory.Limits.hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- Proposition 3 (Freyd): a small-complete small category is a preorder
(the greatest-lower-bound part is the product part of `HasLimits C`). -/
theorem small_complete_is_thin {C : Type u} [SmallCategory C] [HasLimits C] :
    Quiver.IsThin C := by
  infer_instance

/-! ## 3. Limits with parameters -/

/-- Corollary of Theorem 1: if `X` is small-complete, so is every functor
category `P -> X`; limits are computed pointwise. -/
theorem functor_category_smallComplete {X : Type u} [Category.{v} X]
    {P : Type v} [Category.{v} P] (hX : SmallComplete X) :
    SmallComplete (Functor P X) := by
  have : HasLimits X := hX
  change HasLimitsOfSize.{v, v} (Functor P X)
  infer_instance

/-- Theorem 1 (limits with parameters): if each evaluation `E_p S` has a limit
cone `L p`, then stitching these cones together gives a limit cone for `S` in
the functor category. -/
def limits_with_parameters {X : Type u} [Category.{v} X] {P : Type v} [Category.{v} P]
    {J : Type v} [Category.{v} J] (S : Functor J (Functor P X))
    (L : ∀ p : P, LimitCone (S.flip.obj p)) :
    IsLimit (combineCones S L) :=
  combinedIsLimit S L

/-! ## 4. Preservation of limits -/

/-- A continuous functor preserves all small limits. -/
def ContinuousFunctor {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (H : Functor C D) : Prop :=
  PreservesLimits H

/-- Theorem 1: each covariant hom-functor `C(c, -)` preserves all limits. -/
theorem hom_functor_preserves_limits {C : Type u} [Category.{v} C] (c : C) :
    PreservesLimits (coyoneda.obj (op c) : Functor C (Type v)) := by
  change PreservesLimitsOfSize.{v, v} (coyoneda.obj (op c))
  infer_instance

/-- Theorem 2: if `V` creates the limits of `F` and `F` composed with `V` has
a limit, then `V` preserves the limit of `F`. -/
theorem preserves_limit_of_creates {A X : Type u} [Category.{v} A] [Category.{v} X]
    {J : Type u} [Category.{v} J] {F : Functor J A} {V : Functor A X}
    [CreatesLimit F V] [HasLimit (Functor.comp F V)] : PreservesLimit F V :=
  CategoryTheory.preservesLimit_of_createsLimit_and_hasLimit F V

/-- An object `p` is projective when every arrow from `p` factors through
every epi. -/
def IsProjective {C : Type u} [Category.{v} C] (p : C) : Prop :=
  forall {b c : C} (g : Quiver.Hom b c) [Epi g] (h : Quiver.Hom p c),
    exists (h' : Quiver.Hom p b), CategoryStruct.comp h' g = h

/-- An object `q` is injective when every arrow to `q` factors through
every mono. -/
def IsInjective {C : Type u} [Category.{v} C] (q : C) : Prop :=
  forall {a b : C} (m : Quiver.Hom a b) [Mono m] (h : Quiver.Hom a q),
    exists (h' : Quiver.Hom b q), CategoryStruct.comp m h' = h

/-! ## 5. Adjoints on limits -/

/-- Theorem 1: a right adjoint preserves limits. -/
theorem right_adjoint_preserves_limits {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : Functor C D} {G : Functor D C} (adj : Adjunction F G) :
    PreservesLimits G := by
  change PreservesLimitsOfSize.{v, v} G
  exact adj.rightAdjoint_preservesLimits

/-- Theorem 1, cone form: a right adjoint sends limiting cones to limiting cones. -/
noncomputable
def right_adjoint_preserves_limit_cone {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : Functor C D} {G : Functor D C} (adj : Adjunction F G)
    {J : Type v} [Category.{v} J] {T : Functor J D}
    (tau : Cone T) (h : IsLimit tau) : IsLimit (G.mapCone tau) := by
  haveI : PreservesLimits G := right_adjoint_preserves_limits adj
  exact isLimitOfPreserves G h

/-! ## 6. Freyd's adjoint functor theorem -/

/-- The solution set condition for a functor `G : D -> C`: for every object `A`
of `C`, a small family of arrows `A -> G(B_i)` such that every arrow
`A -> G(X)` factors through one of them. -/
def SolutionSetCondition {C D : Type u} [Category.{v} C] [Category.{v} D]
    (G : Functor D C) : Prop :=
  CategoryTheory.SolutionSetCondition.{v} G

/-- Theorem 2 (Freyd adjoint functor theorem): if `D` is small-complete with
small hom-sets, then `G : D -> C` has a left adjoint if and only if it preserves
all small limits and satisfies the solution set condition. -/
theorem freyd_adjoint_functor_theorem {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasLimits D] [LocallySmall.{v} D] (G : Functor D C) :
    G.IsRightAdjoint ↔ PreservesLimits G ∧ SolutionSetCondition G := by
  constructor
  · intro h
    exact ⟨inferInstance, CategoryTheory.solutionSetCondition_of_isRightAdjoint G⟩
  · rintro ⟨hP, hS⟩
    exact CategoryTheory.isRightAdjoint_of_preservesLimits_of_solutionSetCondition G hS

/-! ## 7. Subobjects and generators -/

/-- Definition (generator): an object `S` generates a category when two
parallel arrows that agree after every arrow from `S` are equal. -/
def IsGenerator {C : Type u} [Category.{v} C] (S : C) : Prop :=
  forall {X Y : C} (f g : Quiver.Hom X Y), Not (f = g) ->
    exists (h : Quiver.Hom S X),
      Not (CategoryStruct.comp h f = CategoryStruct.comp h g)

/-- Definition (cogenerator): an object `Q` cogenerates a category when two
parallel arrows that agree before every arrow to `Q` are equal. -/
def IsCogenerator {C : Type u} [Category.{v} C] (Q : C) : Prop :=
  forall {X Y : C} (f g : Quiver.Hom X Y), Not (f = g) ->
    exists (h : Quiver.Hom Y Q),
      Not (CategoryStruct.comp f h = CategoryStruct.comp g h)

/-- The Mac Lane notion of generator is Mathlib's separator. -/
theorem isGenerator_iff_isSeparator {C : Type u} [Category.{v} C] (S : C) :
    Iff (IsGenerator S) (IsSeparator S) := by
  rw [isSeparator_def]
  exact Iff.intro
    (fun h X Y f g hfg =>
      Classical.byContradiction fun hne =>
        Exists.elim (h f g hne) fun k hk => hk (hfg k))
    (fun h X Y f g hne =>
      Classical.byContradiction fun hmiss =>
        hne (h f g fun k =>
          Classical.byContradiction fun hk => hmiss (Exists.intro k hk)))

/-- The Mac Lane notion of cogenerator is Mathlib's coseparator. -/
theorem isCogenerator_iff_isCoseparator {C : Type u} [Category.{v} C] (Q : C) :
    Iff (IsCogenerator Q) (IsCoseparator Q) := by
  rw [isCoseparator_def]
  exact Iff.intro
    (fun h X Y f g hfg =>
      Classical.byContradiction fun hne =>
        Exists.elim (h f g hne) fun k hk => hk (hfg k))
    (fun h X Y f g hne =>
      Classical.byContradiction fun hmiss =>
        hne (h f g fun k =>
          Classical.byContradiction fun hk => hmiss (Exists.intro k hk)))

/-- Lemma: pullbacks of monics are monic (here the projection of the pullback). -/
theorem mono_pullback_fst {C : Type u} [Category.{v} C] {X Y Z : C}
    {f : Quiver.Hom X Z} {g : Quiver.Hom Y Z} [HasPullback f g] [Mono g] :
    Mono (pullback.fst f g) :=
  inferInstance

/-- Definition: an arrow `f : x -> G a` spans `a` when it does not factor
through the image under `G` of a proper monomorphism into `a`. -/
def Spans {A X : Type u} [Category.{v} A] [Category.{v} X] (G : Functor A X)
    {x : X} {a : A} (f : Quiver.Hom x (G.obj a)) : Prop :=
  forall (s : A) (u : Quiver.Hom s a), Mono u -> Not (IsIso u) ->
    Not (exists (h : Quiver.Hom x (G.obj s)),
      CategoryStruct.comp h (G.map u) = f)

/-! ## 8. The special adjoint functor theorem -/

/-- A category is well-powered when the subobjects of each object form a small
set. -/
def WellPoweredCategory (C : Type u) [Category.{v} C] [LocallySmall.{v} C] : Prop :=
  WellPowered.{v} C

/-- Theorem 1 (special initial-object theorem): a small-complete category with
small hom-sets and a small cogenerating set has an initial object. -/
theorem special_initial_object_theorem {C : Type u} [Category.{v} C] [LocallySmall.{v} C]
    [WellPowered.{v} C] [HasLimits C] {P : ObjectProperty C} [ObjectProperty.Small.{v} P]
    (hP : P.IsCoseparating) : HasInitial C :=
  CategoryTheory.hasInitial_of_isCoseparating hP

/-- Theorem 2 (special adjoint functor theorem): a functor from a small-complete,
well-powered category with small hom-sets and a small cogenerating set has a
left adjoint exactly when it preserves small limits. -/
theorem special_adjoint_functor_theorem {A X : Type u} [Category.{v} A] [Category.{v} X]
    [HasLimits A] [LocallySmall.{v} A] [LocallySmall.{v} X] [WellPowered.{v} A]
    {P : ObjectProperty A} [ObjectProperty.Small.{v} P] (hP : P.IsCoseparating)
    (G : Functor A X) :
    G.IsRightAdjoint ↔ PreservesLimits G := by
  constructor
  · intro h
    infer_instance
  · intro h
    exact CategoryTheory.isRightAdjoint_of_preservesLimits_of_isCoseparating hP G

/-! ## 9. Adjoints in topology -/

/-- The forgetful functor `Top -> Set` has a left adjoint, the discrete topology. -/
theorem top_forget_has_left_adjoint :
    (forget TopCat.{u}).IsRightAdjoint :=
  inferInstance

/-- The forgetful functor `Top -> Set` has a right adjoint, the indiscrete
topology. -/
theorem top_forget_has_right_adjoint :
    (forget TopCat.{u}).IsLeftAdjoint :=
  inferInstance

/-- The category of topological spaces is complete. -/
theorem top_complete : HasLimits TopCat.{u} :=
  inferInstance

end CategoriesBook.Ch5
