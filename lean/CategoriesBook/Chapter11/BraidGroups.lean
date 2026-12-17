import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic

/-!
# Categories for the Working Mathematician — Chapter XI, Lean companion

The braid groups and the braid category.
-/

namespace CategoriesBook.Ch11

universe u v

open CategoryTheory
open CategoryTheory.MonoidalCategory

/-! ## 4. The braid groups and the braid category -/

section BraidGroup

-- Lean definition: Artin braid group.
/-- The defining relations of the Artin braid group `B_n`, on the `n`
generators `σ_0, ..., σ_{n-1}`: the braid relation for adjacent generators,
the commutation relation for non-adjacent generators, and the relation
`σ_{n-1} = 1` which removes the last generator. Compare Mac Lane XI.4 (2)-(3). -/
def braidRelations
    (n : ℕ) :
    Set (FreeGroup (Fin n)) :=
  -- Adjacent generators satisfy the braid relation.
  Set.range (fun i : {i : Fin n // i.val + 1 < n} =>
      let a : FreeGroup (Fin n) := FreeGroup.of i.1
      let b : FreeGroup (Fin n) := FreeGroup.of ⟨i.1.val + 1, i.2⟩
      (a * b * a) * (b * a * b)⁻¹)
  -- Non-adjacent generators commute.
  ∪ Set.range (fun p : {p : Fin n × Fin n // p.1.val + 1 < p.2.val} =>
      let a : FreeGroup (Fin n) := FreeGroup.of p.1.1
      let b : FreeGroup (Fin n) := FreeGroup.of p.1.2
      (a * b) * (b * a)⁻¹)
  -- The last generator is the identity.
  ∪ Set.range (fun i : {i : Fin n // i.val + 1 = n} => FreeGroup.of i.1)

-- Lean definition: Artin braid group.
/-- The Artin braid group `B_n` on `n` strings, presented by generators and
relations. -/
abbrev BraidGroup
    (n : ℕ) :
    Type :=
  PresentedGroup (braidRelations n)

/-- The braid generator `σ_i` of `B_n`. -/
def braidGenerator
    (n : ℕ)
    (i : Fin n) :
    BraidGroup n :=
  PresentedGroup.of i

/-- The last generator `σ_{n-1}` is the identity. -/
theorem braidGenerator_last
    (n : ℕ)
    (i : Fin n)
    (h : i.val + 1 = n) :
    braidGenerator n i = 1 := by
  -- Unfold the definitions to expose the defining relations.
  unfold braidGenerator braidRelations
  -- The last relation is the generator itself.
  refine PresentedGroup.one_of_mem ?_
  exact Or.inr ⟨⟨i, h⟩, rfl⟩

-- Lean definition: adjacent transposition.
/-- The adjacent transposition `τ_i = (i, i + 1)` of the symmetric group on
`n` letters; for the last index it is the identity. -/
def adjacentTransposition
    (n : ℕ)
    (i : Fin n) :
    Equiv.Perm (Fin n) :=
  -- Swap i with the next index when it exists.
  if h : i.val + 1 < n then
    Equiv.swap i ⟨i.val + 1, h⟩
  else
    1

-- Lean definition: braid category.
/-- Morphisms of the braid category: a morphism `m → n` is a braid in `B_m`
when `m = n`, and there are no morphisms for `m ≠ n`. -/
inductive BraidHom : ℕ → ℕ → Type
  | mk (n : ℕ) (g : BraidGroup n) : BraidHom n n

-- Lean definition: braid category.
/-- The braid category `B`: objects are natural numbers, and the endomorphisms
of `n` are the elements of `B_n` (Mac Lane, XI.4). -/
def BraidCategory : Type :=
  ℕ

-- Lean definition: braid category.
/-- The category structure on the braid category: composition is
multiplication in the braid group. -/
instance braidCategory : Category BraidCategory where
  Hom m n := BraidHom m n
  id n := BraidHom.mk n 1
  comp {a b c} f g := by
    -- Every morphism is an endomorphism, so both cases have the same index.
    cases f with
    | mk x =>
      cases g with
      | mk y => exact BraidHom.mk a (x * y)
  id_comp f := by
    -- The left unit law follows from 1 * x = x in the braid group.
    cases f with
    | mk x => exact congrArg (BraidHom.mk _) (one_mul x)
  comp_id f := by
    -- The right unit law follows from x * 1 = x in the braid group.
    cases f with
    | mk x => exact congrArg (BraidHom.mk _) (mul_one x)
  assoc f g h := by
    -- Associativity follows from associativity of multiplication.
    cases f with
    | mk x =>
      cases g with
      | mk y =>
        cases h with
        | mk z => exact congrArg (BraidHom.mk _) (mul_assoc x y z)

end BraidGroup

end CategoriesBook.Ch11
