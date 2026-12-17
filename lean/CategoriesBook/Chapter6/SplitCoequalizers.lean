import Mathlib.Algebra.Free
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monad.Coequalizer
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.TopCat.Adjunctions

/-!
# Categories for the Working Mathematician — Chapter VI, Lean companion

Split forks, their absolute coequalizers, Beck's theorem, and lifting
operations (Sections 6 to 8).

Each public declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The chapter is Mac Lane, *Categories for the Working Mathematician*,
Chapter VI, "Monads and Algebras".
-/

namespace CategoriesBook.Ch6

universe u v

open CategoryTheory Limits

/-! ## 6. Split coequalizers -/

-- Lean definition: split fork (Definition 6.27).
/-- A split fork: a fork `a ⇉ b → c` together with `s : c → b` and `t : b → a`
splitting it. -/
structure SplitFork
    {C : Type u} [Category.{v} C] {a b c : C}
    (f g : a ⟶ b) (e : b ⟶ c) where
  -- The fork condition `f ≫ e = g ≫ e`.
  condition : f ≫ e = g ≫ e
  -- A section of `e`.
  s : c ⟶ b
  -- A splitting of `f` along the fork.
  t : b ⟶ a
  -- The section `s` is a right inverse of `e`.
  split_e : s ≫ e = 𝟙 c
  -- The splitting `t` is a left inverse of `f`.
  split_f : t ≫ f = 𝟙 b
  -- The splitting and the section satisfy `t ≫ g = e ≫ s`.
  split_g : t ≫ g = e ≫ s

-- Lean proof of Lemma 6.28 (the coequalizer of a split fork).
/-- The lemma: in a split fork, `e` is a coequalizer of `f` and `g`. -/
def splitFork_isCoequalizer
    {C : Type u} [Category.{v} C]
    {a b c : C} {f g : a ⟶ b} {e : b ⟶ c}
    (h : SplitFork f g e) :
    Limits.IsColimit (Cofork.ofπ e h.condition) := by
  -- Build the cocone morphism from the section `s` and the given cocone.
  refine Limits.Cofork.IsColimit.mk' _ fun s => ?_
  refine ⟨h.s ≫ s.π, ?_, ?_⟩
  · -- Check that the candidate morphism is a cofork.
    calc
      e ≫ (h.s ≫ s.π) = (e ≫ h.s) ≫ s.π := (Category.assoc e h.s s.π).symm
      _ = (h.t ≫ g) ≫ s.π := by rw [h.split_g]
      _ = h.t ≫ (g ≫ s.π) := Category.assoc h.t g s.π
      _ = h.t ≫ (f ≫ s.π) := by rw [s.condition]
      _ = (h.t ≫ f) ≫ s.π := (Category.assoc h.t f s.π).symm
      _ = 𝟙 b ≫ s.π := by rw [h.split_f]
      _ = s.π := Category.id_comp s.π
  · -- Check uniqueness: any other morphism equals the candidate.
    intro m hm
    change e ≫ m = s.π at hm
    calc
      m = 𝟙 c ≫ m := (Category.id_comp m).symm
      _ = (h.s ≫ e) ≫ m := by rw [h.split_e]
      _ = h.s ≫ (e ≫ m) := Category.assoc h.s e m
      _ = h.s ≫ s.π := by rw [hm]

namespace SplitFork

-- Lean proof of Proposition 6.29 (every functor preserves split forks).
/-- Every functor carries a split fork to a split fork. -/
def map
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {a b c : C} {f g : a ⟶ b} {e : b ⟶ c}
    (h : SplitFork f g e) (F : C ⥤ D) :
    SplitFork (F.map f) (F.map g) (F.map e) where
  -- The fork condition follows from functoriality.
  condition := by rw [← F.map_comp, ← F.map_comp, h.condition]
  -- Apply the functor to the section and the splittings.
  s := F.map h.s
  t := F.map h.t
  -- Each splitting equation follows from functoriality.
  split_e := by rw [← F.map_comp, h.split_e, F.map_id]
  split_f := by rw [← F.map_comp, h.split_f, F.map_id]
  split_g := by rw [← F.map_comp, ← F.map_comp, h.split_g]

end SplitFork

-- Lean proof of Corollary 6.30 (split coequalizers are absolute).
/-- Corollary: the coequalizer of a split fork is absolute. -/
def splitFork_absolute
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    (F : C ⥤ D) {a b c : C} {f g : a ⟶ b} {e : b ⟶ c}
    (h : SplitFork f g e) :
    Limits.IsColimit (Cofork.ofπ (F.map e) (h.map F).condition) :=
  -- Apply the previous lemma to the image fork.
  splitFork_isCoequalizer (h.map F)

/-! ## 7. Beck's theorem -/

-- Lean proof of Theorem 6.33 (one direction).
/-- Beck's theorem, equivalence form: if `G` creates coequalizers of `G`-split pairs
(in Mathlib's sense, up to isomorphism of lifted cocones), the comparison functor is an
equivalence. -/
theorem comparisonEquivalenceOfCreatesSplitCoequalizers
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G)
    [Monad.CreatesColimitOfIsSplitPair G] :
    (Monad.comparison h).IsEquivalence :=
  -- Mathlib's monadicity theorem gives the equivalence.
  (Monad.monadicOfCreatesGSplitCoequalizers h).eqv

noncomputable section

-- Lean proof of Theorem 6.33 (the converse).
/-- Beck's theorem, converse of the equivalence form: if the comparison functor is an
equivalence, `G` creates coequalizers of `G`-split pairs (up to isomorphism of lifted
cocones). -/
def createsSplitCoequalizersOfComparisonEquivalence
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G)
    (hK : (Monad.comparison h).IsEquivalence) :
    Monad.CreatesColimitOfIsSplitPair G := by
  -- Package `F ⊣ G` and `h` as a monadic right adjoint.
  letI : MonadicRightAdjoint G := ⟨F, h, hK⟩
  -- Then Mathlib supplies the creation of split coequalizers.
  exact ⟨fun f g _ => Monad.createsGSplitCoequalizersOfMonadic G f g⟩

end

/-! ## 8. Algebras are T-algebras -/

/-- Composition in `Type` applies the second map after the first. -/
private lemma splitFork_comp_apply
    {A B C : Type u} (p : A ⟶ B) (q : B ⟶ C) (a : A) :
    (ConcreteCategory.hom (p ≫ q)) a =
      (ConcreteCategory.hom q) ((ConcreteCategory.hom p) a) :=
  -- This is Mathlib's lemma for composition of maps of types.
  CategoryTheory.comp_apply p q a

namespace SplitFork

/-- The section `s` is a right inverse of `e` at the level of elements. -/
lemma split_e_apply
    {A B X : Type u} {f g : A ⟶ B} {e : B ⟶ X}
    (h : SplitFork f g e) (u : X) :
    e (h.s u) = u := by
  -- Rewrite the equation of morphisms as an equation of functions.
  have hh := ConcreteCategory.congr_hom h.split_e u
  rw [splitFork_comp_apply, CategoryTheory.id_apply] at hh
  exact hh

/-- The splitting `t` is a left inverse of `f` at the level of elements. -/
lemma split_f_apply
    {A B X : Type u} {f g : A ⟶ B} {e : B ⟶ X}
    (h : SplitFork f g e) (x : B) :
    f (h.t x) = x := by
  -- Rewrite the equation of morphisms as an equation of functions.
  have hh := ConcreteCategory.congr_hom h.split_f x
  rw [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hh
  exact hh

/-- The relation `t ≫ g = e ≫ s` holds at the level of elements. -/
lemma split_g_apply
    {A B X : Type u} {f g : A ⟶ B} {e : B ⟶ X}
    (h : SplitFork f g e) (x : B) :
    g (h.t x) = h.s (e x) := by
  -- Rewrite the equation of morphisms as an equation of functions.
  have hh := ConcreteCategory.congr_hom h.split_g x
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hh
  exact hh

/-- The fork condition holds at the level of elements. -/
lemma condition_apply
    {A B X : Type u} {f g : A ⟶ B} {e : B ⟶ X}
    (h : SplitFork f g e) (a : A) :
    e (f a) = e (g a) := by
  -- Rewrite the equation of morphisms as an equation of functions.
  have hh := ConcreteCategory.congr_hom h.condition a
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hh
  exact hh

end SplitFork

-- Lean proof of Proposition 6.37 (existence).
/-- One binary operation lifts across a split coequalizer in `Type`.  This is the
calculation of Theorem 1 for a single binary operator. -/
theorem lift_binary_operation
    {A B X : Type u} {f g : A ⟶ B} {e : B ⟶ X}
    (h : SplitFork f g e) (mA : A → A → A) (mB : B → B → B)
    (hf : ∀ x y : A, f (mA x y) = mB (f x) (f y))
    (hg : ∀ x y : A, g (mA x y) = mB (g x) (g y)) :
    ∃ mX : X → X → X, ∀ x y : B, e (mB x y) = mX (e x) (e y) := by
  -- Define the operation on `X` through the section `s`.
  refine ⟨fun u v => e (mB (h.s u) (h.s v)), ?_⟩
  intro x y
  -- Write `x` and `y` as images under `f`.
  have hfx : f (h.t x) = x := h.split_f_apply x
  have hfy : f (h.t y) = y := h.split_f_apply y
  -- Write `g (h.t x)` and `g (h.t y)` as images under `s`.
  have hgx : g (h.t x) = h.s (e x) := h.split_g_apply x
  have hgy : g (h.t y) = h.s (e y) := h.split_g_apply y
  -- Chain the equations using equivariance and the fork condition.
  calc
    e (mB x y) = e (mB (f (h.t x)) (f (h.t y))) := by rw [hfx, hfy]
    _ = e (f (mA (h.t x) (h.t y))) := by rw [hf]
    _ = e (g (mA (h.t x) (h.t y))) := h.condition_apply _
    _ = e (mB (g (h.t x)) (g (h.t y))) := by rw [hg]
    _ = e (mB (h.s (e x)) (h.s (e y))) := by rw [hgx, hgy]

-- Lean proof of Proposition 6.37 (uniqueness).
/-- The lifted binary operation is unique. -/
theorem lift_binary_operation_unique
    {A B X : Type u} {f g : A ⟶ B} {e : B ⟶ X}
    (h : SplitFork f g e) (mB : B → B → B) (mX : X → X → X)
    (hm : ∀ x y : B, e (mB x y) = mX (e x) (e y)) :
    mX = fun u v => e (mB (h.s u) (h.s v)) := by
  -- Check the equality of the two binary operations pointwise.
  funext u v
  have hu : e (h.s u) = u := h.split_e_apply u
  have hv : e (h.s v) = v := h.split_e_apply v
  calc
    mX u v = mX (e (h.s u)) (e (h.s v)) := by rw [hu, hv]
    _ = e (mB (h.s u) (h.s v)) := (hm (h.s u) (h.s v)).symm

end CategoriesBook.Ch6
