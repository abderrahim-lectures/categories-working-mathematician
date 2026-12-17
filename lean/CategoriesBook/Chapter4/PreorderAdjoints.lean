import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Parametrized
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Data.Set.Image

set_option linter.style.haveILetI false

/-!
# Categories for the Working Mathematician — Chapter IV, Lean companion

Adjoints between preorders: Galois connections and image functors.
The file links Galois connections with adjunctions on preorder categories
and shows that direct image is left adjoint to inverse image.
Each declaration here is cited by a `lean` tag in the LaTeX chapter.
The definitions and main results of Mac Lane's Chapter IV are expressed
through Mathlib's adjunction API (`F ⊣ G`, `Adjunction.homEquiv`, units
and counits), with explicit proofs.
-/

namespace CategoriesBook.Ch4

universe u v

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits

noncomputable section


/-! ## Section 5. Adjoints for preorders -/

-- Lean definition: Galois connection (Definition 4.23).
/-- Definition: a Galois connection from `P` to `Q` is a pair of
order-reversing maps `L : P → Q` and `R : Q → P` with `q ≤ L p ↔ p ≤ R q`. -/
def GaloisConnectionDef
    {P Q : Type u}
    [Preorder P] [Preorder Q]
    (L : P → Q) (R : Q → P) :
    Prop :=
  ∀ p q, q ≤ L p ↔ p ≤ R q

-- Lean proof of Theorem 4.22 (Galois connections and adjunctions on preorders).
/-- Theorem 1: `L : P ⥤ Qᵒᵖ` is left adjoint to `R : Qᵒᵖ ⥤ P` exactly when
the underlying maps form a Galois connection. -/
theorem galoisConnection_iff_adjunction
    {P Q : Type u}
    [Preorder P] [Preorder Q]
    (L : P ⥤ Qᵒᵖ) (R : Qᵒᵖ ⥤ P) :
    Nonempty (L ⊣ R) ↔
      GaloisConnectionDef (fun p => (L.obj p).unop)
        (fun q => R.obj (Opposite.op q)) := by
  constructor
  · rintro ⟨adj⟩ p q
    constructor
    · intro h
      -- Turn `q ≤ L p` into a morphism and apply the adjunction.
      have h' : L.obj p ⟶ Opposite.op q :=
        (CategoryTheory.homOfLE h).op
      have h2 : p ⟶ R.obj (Opposite.op q) :=
        (adj.homEquiv p (Opposite.op q)) h'
      exact CategoryTheory.leOfHom h2
    · intro h
      -- Go the other way through the inverse hom equivalence.
      have h' : p ⟶ R.obj (Opposite.op q) :=
        CategoryTheory.homOfLE h
      have h2 : L.obj p ⟶ Opposite.op q :=
        (adj.homEquiv p (Opposite.op q)).symm h'
      exact CategoryTheory.leOfHom h2.unop
  · intro h
    -- Build the adjunction from the Galois connection.
    refine ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun p q =>
          { toFun := fun f =>
              CategoryTheory.homOfLE
                ((h p q.unop).mp (CategoryTheory.leOfHom f.unop))
            invFun := fun g =>
              (CategoryTheory.homOfLE
                ((h p q.unop).mpr (CategoryTheory.leOfHom g))).op
            left_inv := fun f => Subsingleton.elim _ _
            right_inv := fun g => Subsingleton.elim _ _ }
        homEquiv_naturality_left_symm := fun f g => Subsingleton.elim _ _
        homEquiv_naturality_right := fun f g => Subsingleton.elim _ _ }⟩

-- Lean example: direct image is left adjoint to inverse image.
/-- The direct image functor `f_* : P(U) → P(V)` on the power-set
preorders. -/
def directImageFunctor
    {U V : Type u} (f : U → V) :
    Set U ⥤ Set V :=
  Monotone.functor (f := fun X : Set U => f '' X)
    (fun _ _ h => Set.image_mono (f := f) h)

-- Lean example: direct image is left adjoint to inverse image.
/-- The inverse image functor `f^* : P(V) → P(U)` on the power-set
preorders. -/
def inverseImageFunctor
    {U V : Type u} (f : U → V) :
    Set V ⥤ Set U :=
  Monotone.functor (f := fun Y : Set V => f ⁻¹' Y)
    (fun _ _ h => Set.preimage_mono (f := f) h)

-- Lean example: direct image is left adjoint to inverse image.
/-- The direct image functor `f_* : P(U) → P(V)` is left adjoint to the
inverse image functor `f^* : P(V) → P(U)`. -/
theorem directImage_adjunction
    {U V : Type u} (f : U → V) :
    Nonempty (directImageFunctor f ⊣ inverseImageFunctor f) := by
  -- The adjunction condition is the image-preimage subset equivalence.
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun h =>
            CategoryTheory.homOfLE
              (Set.image_subset_iff.mp (CategoryTheory.leOfHom h))
          invFun := fun h =>
            CategoryTheory.homOfLE
              (Set.image_subset_iff.mpr (CategoryTheory.leOfHom h))
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }⟩

end

end CategoriesBook.Ch4
