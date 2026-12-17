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

Generators, cogenerators, monics and spanning arrows (Section 7).
-/

namespace CategoriesBook.Ch5

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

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

end CategoriesBook.Ch5
