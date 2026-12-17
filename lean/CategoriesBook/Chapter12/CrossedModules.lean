import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-!
# Categories for the Working Mathematician — Chapter XII, Lean companion

Crossed modules and categories in Grp (Mac Lane XII.8).
-/

noncomputable section

namespace CategoriesBook.Ch12

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ## 8. Crossed modules and categories in Grp -/

-- Lean definition: crossed module (Definition 12.24).
/-- A crossed module (Mac Lane XII.8): groups `H` and `P`, an action of `P`
on `H`, and a homomorphism `α : H → P` that respects the action. -/
structure CrossedModule (H P : Type u) [Group H] [Group P] where
  -- The action of `P` on `H`.
  act : P → H → H
  act_one : ∀ h : H, act 1 h = h
  act_mul : ∀ (p q : P) (h : H), act q (act p h) = act (q * p) h
  act_mul_hom : ∀ (p : P) (h k : H),
    act p (h * k) = act p h * act p k
  -- The homomorphism `α` from `H` to `P`.
  α : H →* P
  -- Equivariance: `α (p · h) = p α(h) p⁻¹`.
  respect : ∀ (p : P) (h : H), α (act p h) = p * α h * p⁻¹

/-- The action in a crossed module fixes the identity element. -/
lemma CrossedModule.act_one_arg
    {H P : Type u} [Group H] [Group P]
    (M : CrossedModule H P) (p : P) : M.act p 1 = 1 := by
  -- Compare the two sides of the product law at `1 * 1`.
  have h := M.act_mul_hom p 1 1
  rw [mul_one] at h
  -- Rewrite one factor so that both sides share the same left factor.
  have h' : M.act p 1 * 1 = M.act p 1 * M.act p 1 := by
    rw [mul_one]
    exact h
  exact (mul_left_cancel h').symm

/-- The action in a crossed module preserves inverses. -/
lemma CrossedModule.act_inv
    {H P : Type u} [Group H] [Group P]
    (M : CrossedModule H P) (p : P) (h : H) :
    M.act p h⁻¹ = (M.act p h)⁻¹ := by
  -- It is enough to show the product with `M.act p h` equals `1`.
  apply mul_left_cancel (a := M.act p h)
  calc M.act p h * M.act p h⁻¹ = M.act p (h * h⁻¹) :=
      (M.act_mul_hom p h h⁻¹).symm
    _ = M.act p 1 := by rw [mul_inv_cancel]
    _ = 1 := M.act_one_arg p
    _ = M.act p h * (M.act p h)⁻¹ := (mul_inv_cancel (M.act p h)).symm

-- Lean definition: group category data (Definition 12.27).
/-- The data of a composition on groups `C0` and `C1` used in Mac Lane XII.8.
The function `comp` extends the partial composition to all pairs; the axioms
restrict its behaviour to composable pairs. -/
structure GroupCategoryData (C0 C1 : Type u) [Group C0] [Group C1] where
  -- Domain and codomain homomorphisms.
  d0 : C1 →* C0
  d1 : C1 →* C0
  -- The identity homomorphism.
  i : C0 →* C1
  d0_i : ∀ b : C0, d0 (i b) = b
  d1_i : ∀ b : C0, d1 (i b) = b
  -- The composition operation and its domain and codomain laws.
  comp : C1 → C1 → C1
  comp_d0 : ∀ f g : C1, d1 f = d0 g → d0 (comp f g) = d0 f
  comp_d1 : ∀ f g : C1, d1 f = d0 g → d1 (comp f g) = d1 g
  comp_id_right : ∀ f : C1, comp f (i (d1 f)) = f
  comp_id_left : ∀ f : C1, comp (i (d0 f)) f = f
  -- Associativity and exchange laws.
  assoc : ∀ f g h : C1, d1 f = d0 g → d1 g = d0 h →
    comp (comp f g) h = comp f (comp g h)
  exchange : ∀ f₁ f₂ g₁ g₂ : C1, d1 f₁ = d0 g₁ → d1 f₂ = d0 g₂ →
    comp (f₁ * f₂) (g₁ * g₂) = comp f₁ g₁ * comp f₂ g₂

namespace GroupCategoryData

variable {C0 C1 : Type u} [Group C0] [Group C1] (C : GroupCategoryData C0 C1)

/-- The domain map sends inverses to inverses. -/
lemma d0_inv (x : C1) : C.d0 x⁻¹ = (C.d0 x)⁻¹ := map_inv C.d0 x

/-- The codomain map sends inverses to inverses. -/
lemma d1_inv (x : C1) : C.d1 x⁻¹ = (C.d1 x)⁻¹ := map_inv C.d1 x

-- Lean proof of Theorem 12.28 (composition formula).
/-- In a category object in `Grp`, the composite `g ∘ f` is determined by
the group product: `g ∘ f = f (1_b)^{-1} g` (Mac Lane XII.8). -/
theorem comp_formula
    (f g : C1) (h : C.d1 f = C.d0 g) :
    C.comp f g = f * (C.i (C.d1 f))⁻¹ * g := by
  -- Write `b` for the common endpoint of `f` and `g`.
  let b : C0 := C.d1 f
  -- Let `e` be the identity arrow at `b`.
  let e : C1 := C.i b
  have he0 : C.d0 e = b := C.d0_i b
  have he1 : C.d1 e = b := C.d1_i b
  have hd0g : C.d0 g = b := h.symm
  have hd1f : C.d1 f = b := rfl
  -- Group identities simplify products with `e` and its inverse.
  have hf_eq : f * (e⁻¹ * e) = f := by group
  have hg_eq : e * (e⁻¹ * g) = g := by group
  -- The arrows `f` and `e` are composable.
  have cond_f_e : C.d1 f = C.d0 e := by
    rw [he0]
  -- The two middle factors are composable.
  have cond1b : C.d1 (e⁻¹ * e) = C.d0 (e⁻¹ * g) := by
    calc C.d1 (e⁻¹ * e) = (C.d1 e)⁻¹ * C.d1 e := by rw [map_mul, C.d1_inv]
      _ = b⁻¹ * b := by rw [he1]
      _ = (C.d0 e)⁻¹ * C.d0 g := by rw [he0, hd0g]
      _ = C.d0 e⁻¹ * C.d0 g := by rw [← C.d0_inv e]
      _ = C.d0 (e⁻¹ * g) := by rw [map_mul]
  -- Exchange turns the product of composites into a composite of products.
  have hraw1 := C.exchange f (e⁻¹ * e) e (e⁻¹ * g) cond_f_e cond1b
  rw [hf_eq, hg_eq] at hraw1
  have cond_einv : C.d1 e⁻¹ = C.d0 e⁻¹ := by
    rw [C.d1_inv, C.d0_inv, he1, he0]
  have cond_e_g : C.d1 e = C.d0 g := by
    rw [he1]
    exact hd0g.symm
  have hraw2 := C.exchange e⁻¹ e e⁻¹ g cond_einv cond_e_g
  -- The left and right unit laws simplify the outer factors.
  have hfe : C.comp f e = f := C.comp_id_right f
  have hce : C.comp e g = g := by
    change C.comp (C.i (C.d1 f)) g = g
    rw [h]
    exact C.comp_id_left g
  have hstep1 : C.comp f g = f * ((C.comp e⁻¹ e⁻¹) * g) := by
    rw [hraw1, hfe, hraw2, hce]
  -- Compute `C.comp e⁻¹ e⁻¹ * e` with one more exchange step.
  have hcee : C.comp e e = e := by
    change C.comp (C.i b) (C.i b) = C.i b
    have hleft := C.comp_id_left (C.i b)
    rw [show C.d0 (C.i b) = b from C.d0_i b] at hleft
    exact hleft
  have cond_ee : C.d1 (e⁻¹ * e) = C.d0 (e⁻¹ * e) := by
    calc C.d1 (e⁻¹ * e) = (C.d1 e)⁻¹ * C.d1 e := by rw [map_mul, C.d1_inv]
      _ = b⁻¹ * b := by rw [he1]
      _ = (C.d0 e)⁻¹ * C.d0 e := by rw [he0]
      _ = C.d0 e⁻¹ * C.d0 e := by rw [← C.d0_inv e]
      _ = C.d0 (e⁻¹ * e) := by rw [map_mul]
  have hcond_ee1 : C.d1 e = C.d0 e := by rw [he1, he0]
  have hex1 := C.exchange e (e⁻¹ * e) e (e⁻¹ * e) hcond_ee1 cond_ee
  rw [show e * (e⁻¹ * e) = e from by group] at hex1
  have hex2 := C.exchange e⁻¹ e e⁻¹ e cond_einv hcond_ee1
  rw [hcee] at hex2
  rw [hex2, hcee] at hex1
  have hXe : C.comp e⁻¹ e⁻¹ * e = 1 := by
    calc C.comp e⁻¹ e⁻¹ * e = e⁻¹ * (e * (C.comp e⁻¹ e⁻¹ * e)) := by group
      _ = e⁻¹ * e := by rw [← hex1]
      _ = 1 := by group
  have hXX : C.comp e⁻¹ e⁻¹ = e⁻¹ := by
    calc C.comp e⁻¹ e⁻¹ = C.comp e⁻¹ e⁻¹ * e * e⁻¹ := by group
      _ = 1 * e⁻¹ := by rw [hXe]
      _ = e⁻¹ := by rw [one_mul]
  rw [hstep1, hXX]
  dsimp only [e, b]
  rw [← mul_assoc]

end GroupCategoryData

end CategoriesBook.Ch12
