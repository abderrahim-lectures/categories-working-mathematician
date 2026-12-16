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

Each public declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The chapter is Mac Lane, *Categories for the Working Mathematician*,
Chapter VI, "Monads and Algebras".
-/

namespace CategoriesBook.Ch6

universe u v

open CategoryTheory Limits

/-! ## 1. Monads in a category -/

-- Lean proof of Theorem 6.3 (every adjunction defines a monad).
/-- Every adjunction `F ⊣ G` defines a monad on the source category. -/
def monadOfAdjunction
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    Monad C :=
  -- The monad is already part of the adjunction structure.
  h.toMonad

-- Lean proof of Remark 6.4 (the associative law of a monad).
/-- The associative law for the multiplication of a monad. -/
theorem monadAssocLaw
    {C : Type u} [Category.{v} C]
    (T : Monad C) (X : C) :
    T.map (T.μ.app X) ≫ T.μ.app X =
      T.μ.app (T.obj X) ≫ T.μ.app X :=
  -- This is the associativity field of the monad.
  T.assoc X

-- Lean proof of Remark 6.4 (the left unit law of a monad).
/-- The left unit law for a monad: `η` after `T` is the identity. -/
theorem monadUnitLawLeft
    {C : Type u} [Category.{v} C]
    (T : Monad C) (X : C) :
    T.η.app (T.obj X) ≫ T.μ.app X = 𝟙 (T.obj X) :=
  -- This is the left unit field of the monad.
  T.left_unit X

-- Lean proof of Remark 6.4 (the right unit law of a monad).
/-- The right unit law for a monad: `T` after `η` is the identity. -/
theorem monadUnitLawRight
    {C : Type u} [Category.{v} C]
    (T : Monad C) (X : C) :
    T.map (T.η.app X) ≫ T.μ.app X = 𝟙 (T.obj X) :=
  -- This is the right unit field of the monad.
  T.right_unit X

-- Lean proof of Proposition 6.6 (adjunctions define comonads).
/-- Every adjunction defines a comonad on its target category. -/
def comonadOfAdjunction
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    Comonad D :=
  -- The comonad is already part of the adjunction structure.
  h.toComonad

/-! ## 2. Algebras for a monad -/

-- Lean definition: free T-algebra (Definition 6.11).
/-- The free `T`-algebra on an object `X`: underlying object `T X` with
structure map `μ_X`. -/
def freeAlgebra
    {C : Type u} [Category.{v} C]
    (T : Monad C) (X : C) :
    T.Algebra :=
  -- The free algebra functor sends `X` to its image under `Monad.free`.
  (Monad.free T).obj X

-- Lean definition: morphism of T-algebras (Definition 6.10).
/-- A morphism of `T`-algebras commutes with the structure maps. -/
theorem algebraHomCommutes
    {C : Type u} [Category.{v} C] {T : Monad C}
    {A B : T.Algebra} (f : A ⟶ B) :
    T.map f.f ≫ B.a = A.a ≫ f.f :=
  -- The commuting square is the defining field of the algebra morphism.
  f.h

-- Lean proof of Proposition 6.12 (the structure map from the free algebra).
/-- The structure map `h : T x → x` of a `T`-algebra is a morphism from the free algebra
`⟨T x, μ_x⟩` to `⟨x, h⟩`. -/
def algebraStructureHom
    {C : Type u} [Category.{v} C]
    (T : Monad C) (A : T.Algebra) :
    (Monad.free T).obj A.A ⟶ A where
  -- The underlying morphism is the structure map of `A`.
  f := A.a
  -- The algebra law says this map is a morphism of algebras.
  h := A.assoc.symm

-- Lean proof of Theorem 6.13 (the adjunction).
/-- Theorem 1: the free and forgetful functors for `T`-algebras form an adjunction. -/
def eilenbergMooreAdjunction
    {C : Type u} [Category.{v} C]
    (T : Monad C) :
    T.free ⊣ T.forget :=
  -- Mathlib stores this adjunction as `T.adj`.
  T.adj

-- Lean proof of Theorem 6.13 (the monad).
/-- The monad defined in `X` by the `T`-algebra adjunction is the given monad. -/
def eilenbergMooreMonad
    {C : Type u} [Category.{v} C]
    (T : Monad C) :
    T.adj.toMonad ≅ T :=
  -- Mathlib gives the isomorphism between the two monads.
  Adjunction.adjToMonadIso T

/-! ## 3. The comparison with algebras -/

-- Lean proof of Theorem 6.17 (the comparison functor).
/-- Theorem 1: the comparison functor from an adjunction to the category of algebras. -/
def comparisonFunctor
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    D ⥤ h.toMonad.Algebra :=
  -- The comparison functor is `Monad.comparison` applied to `h`.
  Monad.comparison h

-- Lean proof of Theorem 6.17 (the forgetful functor).
/-- The comparison functor followed by the forgetful functor is the original
right adjoint. -/
theorem comparisonForget
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    Monad.comparison h ⋙ h.toMonad.forget = G :=
  -- The two functors are definitionally equal.
  rfl

-- Lean proof of Theorem 6.17 (the free functor).
/-- The comparison functor followed by the free functor is the original left adjoint. -/
theorem comparisonFree
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    F ⋙ Monad.comparison h = h.toMonad.free :=
  -- This is Mathlib's left comparison lemma.
  Monad.left_comparison h

/-! ## 4. Words and free semigroups -/

-- Lean proof of Proposition 6.20 (the word monad).
/-- The word monad `W` on `Type`: `W X` is the free semigroup on `X`, whose elements are
nonempty words.  It is Mathlib's `FreeSemigroup` monad. -/
abbrev wordMonad : Monad (Type u) :=
  -- Mathlib constructs the monad of the free semigroup on a type.
  CategoryTheory.ofTypeMonad FreeSemigroup.{u}

-- Lean definition: the derived binary operation (Definition 6.23).
/-- The binary operation on a `W`-algebra given by the word of length two. -/
def wordAlgebraOp
    {A : wordMonad.Algebra} (x y : A.A) :
    A.A :=
  -- Apply the structure map of `A` to the word `[x, y]`.
  (ConcreteCategory.hom A.a) (FreeSemigroup.of x * FreeSemigroup.of y)

-- Lean proof of Corollary 6.22 (the unit law for W-algebras).
/-- The unit law says the derived unary operation of a `W`-algebra is the identity. -/
theorem wordAlgebra_unit_point
    {A : wordMonad.Algebra} (z : A.A) :
    (ConcreteCategory.hom A.a) (FreeSemigroup.of z) = z := by
  -- Start from the unit law of the algebra.
  have h := ConcreteCategory.congr_hom A.unit z
  -- Rewrite the unit morphism as the free semigroup singleton.
  change (ConcreteCategory.hom A.a)
      ((ConcreteCategory.hom (wordMonad.η.app A.A)) z) = z at h
  change (ConcreteCategory.hom A.a) (FreeSemigroup.of z) = z at h
  exact h

/-- The associativity law of `A` tested on a word of words. -/
private lemma wordAlgebra_assoc_point
    {A : wordMonad.Algebra}
    (w : FreeSemigroup (FreeSemigroup A.A)) :
    (ConcreteCategory.hom A.a) (joinM (m := FreeSemigroup) w) =
      (ConcreteCategory.hom A.a)
        (FreeSemigroup.map
          (fun u : FreeSemigroup A.A => (ConcreteCategory.hom A.a) u) w) := by
  -- Start from the associativity law of the algebra.
  have h := ConcreteCategory.congr_hom A.assoc w
  -- Rewrite the multiplication and the action of the monad functor.
  change (ConcreteCategory.hom A.a)
      ((ConcreteCategory.hom (wordMonad.μ.app A.A)) w) =
    (ConcreteCategory.hom A.a)
      ((ConcreteCategory.hom (wordMonad.map A.a)) w) at h
  change (ConcreteCategory.hom A.a) (joinM (m := FreeSemigroup) w) =
    (ConcreteCategory.hom A.a)
      ((ConcreteCategory.hom (wordMonad.map A.a)) w) at h
  change (ConcreteCategory.hom A.a) (joinM (m := FreeSemigroup) w) =
    (ConcreteCategory.hom A.a)
      (FreeSemigroup.map
        (fun u : FreeSemigroup A.A => (ConcreteCategory.hom A.a) u) w) at h
  exact h

/-- A map of free semigroups sends a product to the product of the images. -/
private lemma freeSemigroup_map_mul_apply
    {α β : Type u} (f : α → β)
    (a b : FreeSemigroup α) :
    FreeSemigroup.map f (a * b) =
      FreeSemigroup.map f a * FreeSemigroup.map f b :=
  -- This is already a lemma in Mathlib.
  FreeSemigroup.map_mul' f a b

-- Lean proof of Corollary 6.22 (associativity for W-algebras).
/-- The binary operation of a `W`-algebra is associative. -/
theorem wordAlgebraOp_assoc
    {A : wordMonad.Algebra} (x y z : A.A) :
    wordAlgebraOp (wordAlgebraOp x y) z = wordAlgebraOp x (wordAlgebraOp y z) := by
  -- Unfold the binary operation on both sides of the goal.
  have ha : (ConcreteCategory.hom A.a) (FreeSemigroup.of x * FreeSemigroup.of y) =
      wordAlgebraOp x y := rfl
  have hb : (ConcreteCategory.hom A.a) (FreeSemigroup.of y * FreeSemigroup.of z) =
      wordAlgebraOp y z := rfl
  -- Apply the associativity law to the triple `[x, y, z]`.
  have h1 := wordAlgebra_assoc_point (A := A)
    (FreeSemigroup.of (FreeSemigroup.of x * FreeSemigroup.of y) *
      FreeSemigroup.of (FreeSemigroup.of z))
  have h2 := wordAlgebra_assoc_point (A := A)
    (FreeSemigroup.of (FreeSemigroup.of x) *
      FreeSemigroup.of (FreeSemigroup.of y * FreeSemigroup.of z))
  -- Rewrite the first application using the unit law.
  have h1' :
      (ConcreteCategory.hom A.a)
        ((FreeSemigroup.of x * FreeSemigroup.of y) * FreeSemigroup.of z) =
      (ConcreteCategory.hom A.a)
        (FreeSemigroup.of ((ConcreteCategory.hom A.a)
            (FreeSemigroup.of x * FreeSemigroup.of y)) * FreeSemigroup.of z) := by
    have hl : joinM (m := FreeSemigroup)
        (FreeSemigroup.of (FreeSemigroup.of x * FreeSemigroup.of y) *
          FreeSemigroup.of (FreeSemigroup.of z)) =
        (FreeSemigroup.of x * FreeSemigroup.of y) * FreeSemigroup.of z := rfl
    have hr : FreeSemigroup.map
        (fun w : FreeSemigroup A.A => (ConcreteCategory.hom A.a) w)
        (FreeSemigroup.of (FreeSemigroup.of x * FreeSemigroup.of y) *
          FreeSemigroup.of (FreeSemigroup.of z)) =
        FreeSemigroup.of ((ConcreteCategory.hom A.a)
            (FreeSemigroup.of x * FreeSemigroup.of y)) *
          FreeSemigroup.of ((ConcreteCategory.hom A.a) (FreeSemigroup.of z)) := by
      rw [freeSemigroup_map_mul_apply, FreeSemigroup.map_of, FreeSemigroup.map_of]
    rw [hl, hr, wordAlgebra_unit_point] at h1
    exact h1
  -- Rewrite the second application using the unit law.
  have h2' :
      (ConcreteCategory.hom A.a)
        (FreeSemigroup.of x * (FreeSemigroup.of y * FreeSemigroup.of z)) =
      (ConcreteCategory.hom A.a)
        (FreeSemigroup.of x * FreeSemigroup.of ((ConcreteCategory.hom A.a)
            (FreeSemigroup.of y * FreeSemigroup.of z))) := by
    have hl : joinM (m := FreeSemigroup)
        (FreeSemigroup.of (FreeSemigroup.of x) *
          FreeSemigroup.of (FreeSemigroup.of y * FreeSemigroup.of z)) =
        FreeSemigroup.of x * (FreeSemigroup.of y * FreeSemigroup.of z) := rfl
    have hr : FreeSemigroup.map
        (fun w : FreeSemigroup A.A => (ConcreteCategory.hom A.a) w)
        (FreeSemigroup.of (FreeSemigroup.of x) *
          FreeSemigroup.of (FreeSemigroup.of y * FreeSemigroup.of z)) =
        FreeSemigroup.of ((ConcreteCategory.hom A.a) (FreeSemigroup.of x)) *
          FreeSemigroup.of ((ConcreteCategory.hom A.a)
            (FreeSemigroup.of y * FreeSemigroup.of z)) := by
      rw [freeSemigroup_map_mul_apply, FreeSemigroup.map_of, FreeSemigroup.map_of]
    rw [hl, hr, wordAlgebra_unit_point] at h2
    exact h2
  -- Reduce the goal to associativity of multiplication in `FreeSemigroup`.
  change (ConcreteCategory.hom A.a)
      (FreeSemigroup.of (wordAlgebraOp x y) * FreeSemigroup.of z) =
    (ConcreteCategory.hom A.a)
      (FreeSemigroup.of x * FreeSemigroup.of (wordAlgebraOp y z))
  rw [← ha, ← hb, ← h1', ← h2']
  exact congrArg (ConcreteCategory.hom A.a)
    (mul_assoc (FreeSemigroup.of x) (FreeSemigroup.of y) (FreeSemigroup.of z))

/-! ## 5. Free algebras for a monad -/

-- Lean proof of Theorem 6.24 (the Kleisli adjunction).
/-- Theorem 1 (Kleisli): the Kleisli adjunction of a monad `T`. -/
def kleisliAdjunction
    {C : Type u} [Category.{v} C]
    (T : Monad C) :
    Kleisli.Adjunction.toKleisli T ⊣ Kleisli.Adjunction.fromKleisli T :=
  -- Mathlib stores this adjunction as `Kleisli.Adjunction.adj`.
  Kleisli.Adjunction.adj T

-- Lean proof of Theorem 6.24 (the composite functors).
/-- The composite of the Kleisli adjunction's functors is the original endofunctor. -/
theorem kleisliComposite
    {C : Type u} [Category.{v} C]
    (T : Monad C) :
    Kleisli.Adjunction.toKleisli T ⋙ Kleisli.Adjunction.fromKleisli T =
      T.toFunctor := by
  -- Compare the two functors on objects and on morphisms.
  refine CategoryTheory.Functor.ext ?_ ?_
  · -- On objects, both functors are the identity.
    intro X
    rfl
  · -- On morphisms, unfold the Kleisli composition.
    intro X Y f
    dsimp [Kleisli.Adjunction.toKleisli, Kleisli.Adjunction.fromKleisli]
    rw [Category.id_comp, Category.comp_id, Functor.map_comp,
      Category.assoc, T.right_unit, Category.comp_id]

-- Lean proof of Theorem 6.24 (Kleisli composition).
/-- The composite in the Kleisli category, in terms of the underlying morphisms. -/
theorem kleisliComp_of
    {C : Type u} [Category.{v} C] {T : Monad C}
    {x y z : Kleisli T} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).of = f.of ≫ T.map g.of ≫ T.μ.app z.of :=
  -- This holds by definition of composition in the Kleisli category.
  rfl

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

/-! ## 9. Compact Hausdorff spaces -/

noncomputable section

-- Lean proof of Theorem 6.38 (the comparison functor).
/-- The compare functor for the forgetful functor from compacta (algebras for the
ultrafilter monad) to `Type` is an isomorphism of categories.  Compacta are equivalent
to compact Hausdorff spaces. -/
theorem compactum_forget_monadic :
    Functor.IsIso (Monad.comparison Compactum.adj) where
  -- The functor is faithful and full on morphisms.
  faithful := { map_injective := fun {_ _} _ _ h => h }
  full := { map_surjective := fun {_ _} f => ⟨f, rfl⟩ }
  -- Check the condition on the objects.
  bijective_obj := by
    constructor
    · intro _ _ h
      exact h
    · intro X
      exact ⟨X, rfl⟩

end

-- Lean proof of Theorem 6.38 (the equivalence).
/-- Compacta are equivalent to compact Hausdorff spaces. -/
theorem compactum_equiv_compHaus :
    compactumToCompHaus.IsEquivalence :=
  -- This is the equivalence supplied by Mathlib.
  compactumToCompHaus.isEquivalence

end CategoriesBook.Ch6
