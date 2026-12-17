import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Categories for the Working Mathematician — Chapter VII: Monoids and actions

Lean companion for Chapter VII, Sections 3 and 4. Each declaration matches a
`\lean{...}` tag in the LaTeX chapter: monoids and their morphisms in a
monoidal category, the comparison with Mathlib monoid objects, the free monoid
adjunction, and left actions of a monoid on an object.
-/

namespace CategoriesBook.Ch7

universe u v

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory

/-! ## 3. Monoids -/

-- Lean definition: monoid in a monoidal category.
/-- A monoid in a monoidal category: an object `c` with multiplication
`μ : c □ c → c` and unit `η : e → c`, satisfying Mac Lane's associativity and
unit diagrams. The associator is used in Mac Lane's direction, as the inverse
of the Mathlib associator. -/
structure MonoidIn (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    (c : C) where
  -- The unit arrow of the monoid.
  η : 𝟙_ C ⟶ c
  -- The multiplication arrow of the monoid.
  μ : c ⊗ c ⟶ c
  -- Associativity of multiplication, with the associator in Mac Lane's direction.
  assoc : (α_ c c c).inv ≫ (μ ▷ c) ≫ μ = (c ◁ μ) ≫ μ
  -- The left unit law.
  unit_left : (η ▷ c) ≫ μ = (λ_ c).hom
  -- The right unit law.
  unit_right : (c ◁ η) ≫ μ = (ρ_ c).hom

-- Lean definition: morphism of monoids.
/-- A morphism of monoids in a monoidal category, in the sense of Mac Lane. -/
structure MonoidInHom
    {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {c c' : C} (M : MonoidIn C c) (M' : MonoidIn C c') where
  -- The underlying arrow between the carriers.
  hom : c ⟶ c'
  -- The arrow preserves multiplication.
  comm_mul : M.μ ≫ hom = (hom ⊗ₘ hom) ≫ M'.μ
  -- The arrow preserves the unit.
  comm_one : M.η ≫ hom = M'.η

-- Lean definition: monoid to Mathlib monoid object.
/-- Turn a monoid in the book's direction into a Mathlib monoid object. -/
@[instance_reducible]
def monoidInToMonObj
    {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {c : C} (M : MonoidIn C c) :
    MonObj c where
  one := M.η
  mul := M.μ
  one_mul := M.unit_left
  mul_one := M.unit_right
  mul_assoc := by
    -- Rewrite the associativity law with the associator on the left.
    have h := M.assoc
    show (M.μ ▷ c) ≫ M.μ = (α_ c c c).hom ≫ (c ◁ M.μ) ≫ M.μ
    -- Insert the inverse associator, cancel it, then use the book's law.
    calc (M.μ ▷ c) ≫ M.μ
        = (α_ c c c).hom ≫ ((α_ c c c).inv ≫ (M.μ ▷ c) ≫ M.μ) := by
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        _ = (α_ c c c).hom ≫ (c ◁ M.μ) ≫ M.μ := by
            rw [h]

-- Lean definition: Mathlib monoid object to monoid.
/-- Turn a Mathlib monoid object into a monoid in the book's direction. -/
def monoidInOfMonObj
    {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {c : C} (M : MonObj c) :
    MonoidIn C c where
  η := M.one
  μ := M.mul
  assoc := by
    -- Rewrite the associativity law with the associator on the left.
    have h := M.mul_assoc
    show (α_ c c c).inv ≫ (M.mul ▷ c) ≫ M.mul = (c ◁ M.mul) ≫ M.mul
    -- Insert the associator, cancel it, then use Mathlib's law.
    calc (α_ c c c).inv ≫ (M.mul ▷ c) ≫ M.mul
        = (α_ c c c).inv ≫ ((α_ c c c).hom ≫ (c ◁ M.mul) ≫ M.mul) := by
            rw [h]
        _ = ((α_ c c c).inv ≫ (α_ c c c).hom) ≫ (c ◁ M.mul) ≫ M.mul := by
            rw [← Category.assoc]
        _ = (c ◁ M.mul) ≫ M.mul := by
            rw [Iso.inv_hom_id, Category.id_comp]
  unit_left := by
    -- The left unit law is Mathlib's `one_mul`.
    show (M.one ▷ c) ≫ M.mul = (λ_ c).hom
    exact M.one_mul
  unit_right := by
    -- The right unit law is Mathlib's `mul_one`.
    show (c ◁ M.one) ≫ M.mul = (ρ_ c).hom
    exact M.mul_one

-- Lean proof of the monoid object proposition (first inverse law).
/-- The two constructions between monoids in the book's sense and Mathlib
monoid objects are inverse on the data. -/
theorem monoidInOfMonObj_toMonObj
    {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {c : C} (M : MonoidIn C c) :
    monoidInOfMonObj (monoidInToMonObj M) = M := by
  -- Unfold the structure and check equality by reflexivity.
  cases M
  rfl

-- Lean proof of the monoid object proposition (second inverse law).
/-- The two constructions are inverse on Mathlib monoid objects. -/
theorem monoidInToMonObj_ofMonObj
    {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {c : C} (M : MonObj c) :
    monoidInToMonObj (monoidInOfMonObj M) = M := by
  -- Unfold the structure and check equality by reflexivity.
  cases M
  rfl

-- Lean example: ordinary monoids as monoids in types.
/-- Example: every ordinary monoid is a monoid in `(Type, ×, 1)`. -/
def monoidInTypesOfMonoid (M : Type u) [Monoid M] :
    MonoidIn (Type u) M where
  -- The unit sends the point to the identity of the monoid.
  η := TypeCat.ofHom (fun _ : PUnit.{u + 1} => (1 : M))
  -- The multiplication is the ordinary product of the monoid.
  μ := TypeCat.ofHom (fun p : M × M => p.1 * p.2)
  -- Associativity is the associativity of the ordinary monoid.
  assoc := by
    -- Check the law on pairs of elements.
    ext p
    change (p.1 * p.2.1) * p.2.2 = p.1 * (p.2.1 * p.2.2)
    exact mul_assoc p.1 p.2.1 p.2.2
  -- The left unit law is the left unit law of the ordinary monoid.
  unit_left := by
    -- Check the law on pairs of elements.
    ext p
    change (1 : M) * p.2 = p.2
    exact one_mul p.2
  -- The right unit law is the right unit law of the ordinary monoid.
  unit_right := by
    -- Check the law on pairs of elements.
    ext p
    change p.1 * (1 : M) = p.1
    exact mul_one p.1

-- Lean example: monoids in types are ordinary monoids.
/-- Conversely, every monoid in `(Type, ×, 1)` is an ordinary monoid. -/
@[instance_reducible]
def monoidOfMonoidInTypes (M : Type u) (M' : MonoidIn (Type u) M) :
    Monoid M where
  -- Multiplication is the multiplication arrow of the monoid object.
  mul x y := M'.μ (x, y)
  -- The unit is the unit arrow applied to the unique point.
  one := M'.η PUnit.unit
  -- Associativity follows from the associativity law of the monoid object.
  mul_assoc x y z := by
    have h :=
      congrArg (fun f : M ⊗ (M ⊗ M) ⟶ M => f (x, (y, z))) M'.assoc
    -- Simplify the composed arrows on pairs of elements.
    simp only [types_comp_apply, types_tensorObj_def, whiskerRight_apply,
      whiskerLeft_apply, associator_inv_apply] at h
    exact h
  -- The left unit law follows from the left unit law of the monoid object.
  one_mul x := by
    have h :=
      congrArg (fun f : 𝟙_ (Type u) ⊗ M ⟶ M => f (PUnit.unit, x)) M'.unit_left
    -- Simplify the composed arrows on pairs of elements.
    simp only [types_comp_apply, types_tensorObj_def, types_tensorUnit_def,
      whiskerRight_apply, leftUnitor_hom_apply] at h
    exact h
  -- The right unit law follows from the right unit law of the monoid object.
  mul_one x := by
    have h :=
      congrArg (fun f : M ⊗ 𝟙_ (Type u) ⟶ M => f (x, PUnit.unit)) M'.unit_right
    -- Simplify the composed arrows on pairs of elements.
    simp only [types_comp_apply, types_tensorObj_def, types_tensorUnit_def,
      whiskerLeft_apply, rightUnitor_hom_apply] at h
    exact h

-- Lean proof of the free monoid theorem (case of types).
/-- Theorem 3.2 in the case `B = Set`: the free monoid functor on types is
left adjoint to the forgetful functor to monoids. The general statement for
any monoidal category with distributive denumerable coproducts is not
formalized here (weakened form). -/
def freeMonoidAdjunction : MonCat.free ⊣ forget MonCat.{u} :=
  MonCat.adj

/-! ## 4. Actions -/

-- Lean definition: left action.
/-- A left action of a monoid `c` on an object `a`: an arrow
`ν : c □ a → a` satisfying the associativity and unit diagrams. -/
structure LeftAction {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (c : C) [MonObj c] (a : C) where
  -- The action arrow.
  act : c ⊗ a ⟶ a
  -- The unit law for the action.
  unit : (MonObj.one (X := c) ▷ a) ≫ act = (λ_ a).hom
  -- The associativity law for the action.
  assoc :
    (α_ c c a).inv ≫ (MonObj.mul (X := c) ▷ a) ≫ act = (c ◁ act) ≫ act

-- Lean example: the left regular representation.
/-- The left regular representation: a monoid `c` acts on itself by `μ`. -/
def regularAction {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (c : C) [MonObj c] : LeftAction c c where
  -- The action is multiplication.
  act := MonObj.mul (X := c)
  -- The unit law is the left unit law of the monoid.
  unit := MonObj.one_mul c
  -- The associativity law is the flipped associativity law of the monoid.
  assoc := (MonObj.mul_assoc_flip c).symm

-- Lean definition: morphism of left actions.
/-- A morphism of left actions: an arrow `f : a → a'` compatible with the
actions. -/
structure LeftActionHom
    {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (c : C) [MonObj c] {a a' : C}
    (A : LeftAction c a) (A' : LeftAction c a') where
  -- The underlying arrow.
  hom : a ⟶ a'
  -- The arrow commutes with the actions.
  comm : (c ◁ hom) ≫ A'.act = A.act ≫ hom

end CategoriesBook.Ch7
