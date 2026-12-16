import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic

/-!
# Categories for the Working Mathematician — Chapter XI, Lean companion

Each declaration matches a `\lean{...}` tag in the LaTeX chapter.

Some results of the chapter are stated in a faithful special form:
* The symmetric coherence theorem (XI.1, Theorem 1) is represented by the
  involutivity of the braiding and by the unit and hexagon identities.
* The strictification theorem (XI.3, Theorem 1) is represented by the
  monoidal coherence theorem for the free monoidal category.
* The braid category is defined here with its morphism sets only; its
  monoidal and braided structures are not constructed.
-/

namespace CategoriesBook.Ch11

universe u v

open CategoryTheory
open CategoryTheory.MonoidalCategory

/-! ## 1. Symmetric monoidal categories -/

-- Lean definition: monoidal category.
/-- A monoidal category (Mac Lane XI.1): a category with a tensor product, a
unit object, and natural isomorphisms for associativity and the two unit laws,
satisfying the pentagon and triangle axioms. -/
abbrev MonoidalCategoryData
    (C : Type u)
    [Category.{v} C] :=
  CategoryTheory.MonoidalCategory.{v} C

section SymmetricMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

-- Lean definition: braided monoidal category.
/-- A braided monoidal category (Mac Lane XI.1): a monoidal category equipped
with a braiding satisfying the two hexagon identities. -/
abbrev BraidedMonoidalCategory
    (C : Type u)
    [Category.{v} C]
    [MonoidalCategory.{v} C] :=
  BraidedCategory C

-- Lean definition: braiding.
/-- The braiding isomorphism `γ_{a,b} : a ⊗ b ≅ b ⊗ a` of a braided
monoidal category. -/
def braiding
    [BraidedCategory C]
    (a b : C) :
    a ⊗ b ≅ b ⊗ a :=
  BraidedCategory.braiding a b

/-- The braiding is natural in both variables. -/
theorem braiding_naturality
    [BraidedCategory C]
    {X X' Y Y' : C}
    (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (braiding X' Y').hom =
      (braiding X Y).hom ≫ (g ⊗ₘ f) :=
  BraidedCategory.braiding_naturality f g

/-- Compatibility of the braiding with the unit object, Mac Lane XI.1 (6). -/
theorem braiding_unit_condition
    [BraidedCategory C]
    (X : C) :
    (braiding X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom :=
  braiding_leftUnitor X

/-- The first hexagon of a braiding, Mac Lane XI.1 (7). -/
theorem braiding_hexagon_forward
    [BraidedCategory C]
    (X Y Z : C) :
    (α_ X Y Z).hom ≫ (braiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braiding X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
        (Y ◁ (braiding X Z).hom) :=
  BraidedCategory.hexagon_forward X Y Z

/-- The second hexagon of a braiding, Mac Lane XI.1 (7). -/
theorem braiding_hexagon_reverse
    [BraidedCategory C]
    (X Y Z : C) :
    (α_ X Y Z).inv ≫ (braiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braiding Y Z).hom) ≫ (α_ X Z Y).inv ≫
        ((braiding X Z).hom ▷ Y) :=
  BraidedCategory.hexagon_reverse X Y Z

-- Lean definition: symmetric monoidal category.
/-- A symmetric monoidal category (Mac Lane XI.1 (8)): a braided monoidal
category in which the braiding is its own inverse. -/
abbrev SymmetricMonoidalCategory
    (C : Type u)
    [Category.{v} C]
    [MonoidalCategory.{v} C] :=
  SymmetricCategory C

-- Lean proof of Theorem 11.10 (involution and unit parts).
/-- The involution and unit parts of symmetric coherence (Mac Lane XI.1,
Theorem 1), the part formalized here. -/
theorem symmetric_coherence_basic
    [SymmetricCategory C]
    (a b : C) :
    (braiding a b).hom ≫ (braiding b a).hom = 𝟙 (a ⊗ b) ∧
      (braiding a (𝟙_ C)).hom ≫ (λ_ a).hom = (ρ_ a).hom :=
  -- The two parts are the symmetry and the left unitor of the braiding.
  ⟨SymmetricCategory.symmetry a b, braiding_leftUnitor a⟩

-- Lean proof of Proposition 11.7 (inverse of a braiding).
/-- The inverse of a braiding is again a braiding. -/
@[instance_reducible]
def inverseBraiding
    [BraidedCategory C] :
    BraidedCategory C :=
  -- The reverse braiding swaps the two arguments of the braiding.
  CategoryTheory.reverseBraiding C

-- Lean proof of Proposition 11.9 (both identities).
/-- In a symmetric monoidal category the braiding is its own inverse. -/
theorem symmetric_braiding_comp
    [SymmetricCategory C]
    (a b : C) :
    (braiding a b).hom ≫ (braiding b a).hom = 𝟙 (a ⊗ b) :=
  SymmetricCategory.symmetry a b

-- Lean proof of Proposition 11.9 (both identities).
/-- In a symmetric monoidal category the reverse braiding is the inverse of
the braiding. -/
theorem symmetric_braiding_swap_eq_inv
    [SymmetricCategory C]
    (a b : C) :
    (braiding b a).hom = (braiding a b).inv :=
  SymmetricCategory.braiding_swap_eq_inv_braiding a b

end SymmetricMonoidal

/-! ## 2. Monoidal functors -/

section MonoidalFunctors

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]

-- Lean definition: monoidal functor.
/-- The data of a monoidal functor `(F, F₂, F₀)` of Mac Lane XI.2. The fields
are the unit map `ε : e' ⟶ F e` and the tensor map
`μ a b : F a ⊗ F b ⟶ F(a ⊗ b)`. -/
abbrev MonoidalFunctorData
    {F : C ⥤ D} :=
  F.LaxMonoidal

-- Lean definition: strong monoidal functor.
/-- A strong monoidal functor has invertible unit and tensor maps. -/
abbrev StrongMonoidalFunctor
    {F : C ⥤ D} :=
  F.Monoidal

-- Lean definition: monoidal natural transformation.
/-- A monoidal natural transformation between two monoidal functors. -/
abbrev MonoidalNaturalTransformation
    {F G : C ⥤ D}
    [F.LaxMonoidal]
    [G.LaxMonoidal]
    (θ : F ⟶ G) :=
  NatTrans.IsMonoidal θ

/-- The tensor map of a monoidal functor is natural in both variables. -/
theorem monoidalFunctor_tensor_natural
    {F : C ⥤ D}
    [F.LaxMonoidal]
    {a b a' b' : C}
    (f : a ⟶ a')
    (g : b ⟶ b') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F a' b' =
      Functor.LaxMonoidal.μ F a b ≫ F.map (f ⊗ₘ g) :=
  Functor.LaxMonoidal.μ_natural F f g

/-- The unit map of a monoidal functor satisfies the left unit condition. -/
theorem monoidalFunctor_left_unit
    {F : C ⥤ D}
    [F.LaxMonoidal]
    (a : C) :
    (λ_ (F.obj a)).hom =
      Functor.LaxMonoidal.ε F ▷ F.obj a ≫
        Functor.LaxMonoidal.μ F (𝟙_ C) a ≫
          F.map (λ_ a).hom :=
  Functor.LaxMonoidal.left_unitality F a

/-- The tensor map of a monoidal functor satisfies associativity. -/
theorem monoidalFunctor_associativity
    {F : C ⥤ D}
    [F.LaxMonoidal]
    (a b c : C) :
    Functor.LaxMonoidal.μ F a b ▷ F.obj c ≫
        Functor.LaxMonoidal.μ F (a ⊗ b) c ≫ F.map (α_ a b c).hom =
      (α_ (F.obj a) (F.obj b) (F.obj c)).hom ≫
        F.obj a ◁ Functor.LaxMonoidal.μ F b c ≫
          Functor.LaxMonoidal.μ F a (b ⊗ c) :=
  Functor.LaxMonoidal.associativity F a b c

/-- The unit compatibility of a monoidal natural transformation (Mac Lane
XI.2 (6)). -/
theorem monoidalNatTrans_unit
    {F G : C ⥤ D}
    [F.LaxMonoidal]
    [G.LaxMonoidal]
    (θ : F ⟶ G)
    [NatTrans.IsMonoidal θ] :
    Functor.LaxMonoidal.ε F ≫ θ.app (𝟙_ C) = Functor.LaxMonoidal.ε G :=
  NatTrans.IsMonoidal.unit (τ := θ)

/-- The tensor compatibility of a monoidal natural transformation (Mac Lane
XI.2 (5)). -/
theorem monoidalNatTrans_tensor
    {F G : C ⥤ D}
    [F.LaxMonoidal]
    [G.LaxMonoidal]
    (θ : F ⟶ G)
    [NatTrans.IsMonoidal θ]
    (a b : C) :
    Functor.LaxMonoidal.μ F a b ≫ θ.app (a ⊗ b) =
      (θ.app a ⊗ₘ θ.app b) ≫ Functor.LaxMonoidal.μ G a b :=
  NatTrans.IsMonoidal.tensor (τ := θ) a b

-- Lean proof of Proposition 11.13 (composite of monoidal functors).
/-- The composite of two monoidal functors is monoidal. -/
@[instance_reducible]
def monoidalFunctorComp
    {E : Type u}
    [Category.{v} E]
    [MonoidalCategory.{v} E]
    (F : C ⥤ D)
    (G : D ⥤ E)
    [F.LaxMonoidal]
    [G.LaxMonoidal] :
    (F ⋙ G).LaxMonoidal :=
  -- The monoidal structure of the composite comes from the instances.
  inferInstance

-- Lean definition: braided monoidal functor.
/-- A braided monoidal functor commutes with the braidings, Mac Lane XI.2
(10). -/
theorem braidedFunctor_commutes_braiding
    {E : Type u}
    [Category.{v} E]
    [MonoidalCategory.{v} E]
    [BraidedCategory C]
    [BraidedCategory E]
    (F : C ⥤ E)
    [F.LaxBraided]
    (a b : C) :
    Functor.LaxMonoidal.μ F a b ≫ F.map (braiding a b).hom =
      (braiding (F.obj a) (F.obj b)).hom ≫
        Functor.LaxMonoidal.μ F b a :=
  Functor.LaxBraided.braided (F := F) a b

-- Lean definition: braided monoidal functor.
/-- A braided monoidal functor is a monoidal functor that preserves the
braidings (Mac Lane XI.2 (10)). -/
abbrev BraidedMonoidalFunctor
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [MonoidalCategory.{v} C]
    [MonoidalCategory.{v} D]
    [BraidedCategory C]
    [BraidedCategory D]
    (F : C ⥤ D) :=
  F.LaxBraided

end MonoidalFunctors

/-! ## 3. Strict monoidal categories -/

section StrictMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

-- Lean definition: strict monoidal category.
/-- A strict monoidal category: the tensor product is strictly associative and
strictly unital on objects, and the structure isomorphisms are the canonical
equality morphisms. -/
class StrictMonoidalCategory
    (C : Type u)
    [Category.{v} C]
    [MonoidalCategory.{v} C] : Prop where
  /-- The tensor product is strictly associative on objects. -/
  assoc_obj : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  /-- The associator is the canonical morphism for the object equality. -/
  associator_eq :
    ∀ X Y Z : C, (α_ X Y Z).hom = eqToHom (assoc_obj X Y Z)
  /-- The unit object is a strict left unit on objects. -/
  left_unit_obj : ∀ X : C, 𝟙_ C ⊗ X = X
  /-- The left unitor is the canonical morphism for the object equality. -/
  leftUnitor_eq : ∀ X : C, (λ_ X).hom = eqToHom (left_unit_obj X)
  /-- The unit object is a strict right unit on objects. -/
  right_unit_obj : ∀ X : C, X ⊗ 𝟙_ C = X
  /-- The right unitor is the canonical morphism for the object equality. -/
  rightUnitor_eq : ∀ X : C, (ρ_ X).hom = eqToHom (right_unit_obj X)

-- Lean proof of Theorem 11.20 (free monoidal category form).
/-- The monoidal coherence theorem in the form used by Mathlib: the free
monoidal category over a type is thin. This is the weak version we prove for
Mac Lane XI.3, Theorem 2. -/
theorem monoidal_coherence_free
    {A : Type u}
    {X Y : FreeMonoidalCategory A}
    (f g : X ⟶ Y) :
    f = g :=
  Subsingleton.elim f g

end StrictMonoidal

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

/-! ## 5. Braided coherence -/

section BraidedCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

-- Lean proof of Theorem 11.33 (Yang--Baxter form).
/-- The Yang--Baxter equation, that is, the braid relation for the braiding on
a triple tensor product. It is the formal core of the braid relation in
Mac Lane XI.4 (2) and XI.5. -/
theorem braiding_yang_baxter
    (X Y Z : C) :
    (α_ X Y Z).inv ≫ (braiding X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (braiding X Z).hom ≫ (α_ Y Z X).inv ≫
          (braiding Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      X ◁ (braiding Y Z).hom ≫ (α_ X Z Y).inv ≫
          (braiding X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
            Z ◁ (braiding X Y).hom :=
  BraidedCategory.yang_baxter X Y Z

end BraidedCoherence

/-! ## 6. Perspectives -/

section Perspectives

/-- Example: the discrete category on a commutative monoid is braided
monoidal. -/
@[instance_reducible]
noncomputable def discreteBraided
    (M : Type u)
    [CommMonoid M] :
    BraidedCategory (Discrete M) :=
  inferInstance

end Perspectives

end CategoriesBook.Ch11
