import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import CategoriesBook.Chapter8.KernelsAndCokernels

/-!
# Categories for the Working Mathematician — Chapter VIII, Lean companion

Diagram lemmas: pullbacks, the short five lemma, the five lemma, the snake
lemma and pseudoelement rules.

Each declaration here matches a `\lean{...}` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch8

universe u v u' v'

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Preadditive

/-! ## 4. Diagram lemmas -/

-- Lean proof of the pullback-of-an-epi proposition.
/-- Pullback of an epimorphism in an abelian category is an epimorphism. -/
theorem pullback_epi_of_epi
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y Z : C}
    (f : X ⟶ Z)
    (g : Y ⟶ Z)
    [Epi f] :
    Epi (pullback.snd f g) :=
  -- This is Mathlib's `Abelian.epi_pullback_of_epi_f`.
  Abelian.epi_pullback_of_epi_f f g

-- Lean proof of the kernel part of the pullback proposition.
/-- The composite of the kernel of `pullback.snd f g` with `pullback.fst f g`
is a kernel of `f`. -/
theorem pullback_kernel_isKernel
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y Z : C}
    (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    IsKernel (kernel.ι (pullback.snd f g) ≫ pullback.fst f g) f := by
  -- The composite kills `f` by the pullback square and the kernel condition.
  have hzero :
      (kernel.ι (pullback.snd f g) ≫ pullback.fst f g) ≫ f = 0 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      kernel.condition, zero_comp]
  refine ⟨hzero, ⟨?_⟩⟩
  -- Define the candidate lift for each `h` with `h ≫ f = 0`.
  let liftFun : ∀ {W : C} (h : W ⟶ X), h ≫ f = 0 →
      (W ⟶ kernel (pullback.snd f g)) :=
    fun {W} h hh =>
      (KernelFork.IsLimit.lift'
        (kernelIsKernel (pullback.snd f g))
        (pullback.lift h 0 (by simpa using hh)) (by simp)).1
  -- Verify the universal property of the kernel fork with `liftFun`.
  apply KernelFork.IsLimit.ofι _ _ liftFun
  · -- The lift recovers the given arrow `h`.
    intro W h hh
    have hl := (KernelFork.IsLimit.lift'
      (kernelIsKernel (pullback.snd f g))
      (pullback.lift h 0 (by simpa using hh)) (by simp)).2
    have hl' : (KernelFork.IsLimit.lift'
        (kernelIsKernel (pullback.snd f g))
        (pullback.lift h 0 (by simpa using hh)) (by simp)).1 ≫
          kernel.ι (pullback.snd f g) =
            pullback.lift h 0 (by simpa using hh) := by
      simpa using hl
    dsimp [liftFun]
    rw [← Category.assoc, hl', pullback.lift_fst]
  · -- The lift is unique: any `m` with `m ≫ kernel.ι = u` equals it.
    intro W h hh m hm
    let u : W ⟶ pullback f g := pullback.lift h 0 (by simpa using hh)
    have hl := (KernelFork.IsLimit.lift'
      (kernelIsKernel (pullback.snd f g)) u (by simp [u])).2
    have hl' : (KernelFork.IsLimit.lift'
        (kernelIsKernel (pullback.snd f g)) u (by simp [u])).1 ≫
          kernel.ι (pullback.snd f g) = u := by
      simpa using hl
    -- Check the two components of `m ≫ kernel.ι`.
    have hfst : (m ≫ kernel.ι (pullback.snd f g)) ≫
        pullback.fst f g = h := by
      rw [Category.assoc, hm]
    have hsnd : (m ≫ kernel.ι (pullback.snd f g)) ≫
        pullback.snd f g = 0 := by
      rw [Category.assoc, kernel.condition, comp_zero]
    -- Equal composites with the pullback projections give the same map.
    have hu : m ≫ kernel.ι (pullback.snd f g) = u := by
      apply pullback.hom_ext
      · simp only [u, pullback.lift_fst]
        exact hfst
      · simp only [u, pullback.lift_snd]
        exact hsnd
    dsimp [liftFun]
    exact (cancel_mono (kernel.ι (pullback.snd f g))).1 (by rw [hu, hl'])

-- Lean proof of the mono half of the short five lemma.
/-- The short five lemma: if in a morphism of short exact sequences the outer
vertical arrows are mono, then the middle arrow is mono. -/
theorem short_five_lemma_mono
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {S₁ S₂ : ShortComplex C}
    (φ : S₁ ⟶ S₂)
    (h₁ : S₁.ShortExact)
    (h₂ : S₂.ShortExact)
    [Mono φ.τ₁]
    [Mono φ.τ₃] :
    Mono φ.τ₂ := by
  -- A short exact complex is exact and has monic first arrows.
  have _ : Mono S₁.f := h₁.mono_f
  have _ : Mono S₂.f := h₂.mono_f
  -- Apply Mathlib's version of the mono half of the lemma.
  exact ShortComplex.mono_τ₂_of_exact_of_mono φ h₁.exact

-- Lean proof of the epi half of the short five lemma.
/-- The short five lemma: if in a morphism of short exact sequences the outer
vertical arrows are epi, then the middle arrow is epi. -/
theorem short_five_lemma_epi
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {S₁ S₂ : ShortComplex C}
    (φ : S₁ ⟶ S₂)
    (h₁ : S₁.ShortExact)
    (h₂ : S₂.ShortExact)
    [Epi φ.τ₁]
    [Epi φ.τ₃] :
    Epi φ.τ₂ := by
  -- A short exact complex is exact and has epi second arrows.
  have _ : Epi S₁.g := h₁.epi_g
  have _ : Epi S₂.g := h₂.epi_g
  -- Apply Mathlib's version of the epi half of the lemma.
  exact ShortComplex.epi_τ₂_of_exact_of_epi φ h₂.exact

-- Lean proof of the five lemma.
/-- The five lemma: in a morphism of exact rows with five objects, if four
vertical arrows are isomorphisms, then the fifth is an isomorphism. -/
theorem five_lemma
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {R₁ R₂ : ComposableArrows C 4}
    (hR₁ : R₁.Exact)
    (hR₂ : R₂.Exact)
    (φ : R₁ ⟶ R₂)
    (h0 : IsIso (ComposableArrows.app' φ 0))
    (h1 : IsIso (ComposableArrows.app' φ 1))
    (h3 : IsIso (ComposableArrows.app' φ 3))
    (h4 : IsIso (ComposableArrows.app' φ 4)) :
    IsIso (ComposableArrows.app' φ 2) := by
  -- Expose the outer isomorphism instances for the Mathlib lemma.
  let _ : IsIso (ComposableArrows.app' φ 0) := h0
  let _ : IsIso (ComposableArrows.app' φ 4) := h4
  -- Apply the five lemma in the form given by Mathlib.
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hR₁ hR₂ φ
    (inferInstance : Epi (ComposableArrows.app' φ 0)) h1 h3
    (inferInstance : Mono (ComposableArrows.app' φ 4))

-- Lean proof of the snake lemma.
/-- The snake lemma: a snake input in an abelian category gives an exact
sequence across the kernels and cokernels of a map of short complexes. -/
theorem snake_lemma
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    (S : ShortComplex.SnakeInput C)
    [Mono S.L₁.f]
    [Epi S.L₂.g] :
    S.composableArrows.Exact ∧ Mono S.L₀.f ∧ Epi S.L₃.g :=
  -- Combine the exactness, the mono and the epi parts of the snake input.
  ⟨S.snake_lemma, S.mono_L₀_f, S.epi_L₃_g⟩

-- Lean proof of rule (i) of the diagram-chase rules.
/-- Rule (i) of the elementary rules for chasing diagrams: an arrow is monic
exactly when a member sent to zero is zero. -/
theorem pseudo_mono_iff
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y : C}
    (f : X ⟶ Y) :
    Mono f ↔ (∀ x : Abelian.Pseudoelement X,
      Abelian.Pseudoelement.pseudoApply f x = 0 → x = 0) := by
  constructor
  · -- A monic arrow sends only zero to zero.
    intro hf x hx
    exact Abelian.Pseudoelement.zero_of_map_zero f
      (Abelian.Pseudoelement.pseudo_injective_of_mono f) x hx
  · -- Conversely, the zero property makes the arrow monic.
    intro h
    exact Abelian.Pseudoelement.mono_of_zero_of_map_zero f h

-- Lean proof of rule (iii) of the diagram-chase rules.
/-- Rule (iii) of the elementary rules for chasing diagrams: an arrow is epi
exactly when each member of its codomain comes from a member of its domain. -/
theorem pseudo_epi_iff
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y : C}
    (f : X ⟶ Y) :
    Epi f ↔ (∀ y : Abelian.Pseudoelement Y,
      ∃ x : Abelian.Pseudoelement X,
        Abelian.Pseudoelement.pseudoApply f x = y) := by
  constructor
  · -- An epi arrow is surjective on pseudoelements.
    intro hf
    exact Abelian.Pseudoelement.pseudo_surjective_of_epi f
  · -- Conversely, surjectivity on pseudoelements makes the arrow epi.
    intro h
    exact Abelian.Pseudoelement.epi_of_pseudo_surjective f h

-- Lean proof of rule (v) of the diagram-chase rules.
/-- Rule (v) of the elementary rules for chasing diagrams: a composable pair
is exact exactly when it is zero on pairs and every member killed by the
second arrow comes from the first. -/
theorem pseudo_exact_iff
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    (S : ShortComplex C) :
    S.Exact ↔ (∀ b : Abelian.Pseudoelement S.X₂,
      Abelian.Pseudoelement.pseudoApply S.g b = 0 →
        ∃ a : Abelian.Pseudoelement S.X₁,
          Abelian.Pseudoelement.pseudoApply S.f a = b) := by
  constructor
  · -- Exactness gives the pseudoelement lifting property.
    intro hS
    exact Abelian.Pseudoelement.pseudo_exact_of_exact hS
  · -- Conversely, the lifting property gives exactness.
    intro h
    exact Abelian.Pseudoelement.exact_of_pseudo_exact S h

end CategoriesBook.Ch8
