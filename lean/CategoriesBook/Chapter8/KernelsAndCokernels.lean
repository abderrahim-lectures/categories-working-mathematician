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

/-!
# Categories for the Working Mathematician — Chapter VIII, Lean companion

Kernels and cokernels in categories with zero morphisms.

Each declaration here matches a `\lean{...}` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch8

universe u v u' v'

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Preadditive

/-! ## 1. Kernels and cokernels -/

-- Lean definition: kernel.
/-- A morphism `k : X ⟶ Y` is a kernel of `f : Y ⟶ Z` when `k ≫ f = 0`
and every arrow killed by `f` factors uniquely through `k`. -/
def IsKernel
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y Z : C}
    (k : X ⟶ Y)
    (f : Y ⟶ Z) :
    Prop :=
  -- A witness gives `k ≫ f = 0` and the limit of the kernel fork.
  ∃ (h : k ≫ f = 0), Nonempty (IsLimit (KernelFork.ofι k h))

-- Lean proof of the lemma that a kernel is monic.
/-- Every kernel is monic. -/
theorem isKernel_mono
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y Z : C}
    {k : X ⟶ Y}
    {f : Y ⟶ Z}
    (hk : IsKernel k f) :
    Mono k := by
  -- Unpack the zero condition and the limit of the kernel fork.
  obtain ⟨h, ⟨hl⟩⟩ := hk
  -- For a fork, the leg is monic when the fork is a limit.
  exact Fork.IsLimit.mono hl

-- Lean definition: cokernel.
/-- A morphism `c : Y ⟶ Z` is a cokernel of `f : X ⟶ Y` when `f ≫ c = 0`
and every arrow killing `f` factors uniquely through `c`. -/
def IsCokernel
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y Z : C}
    (c : Y ⟶ Z)
    (f : X ⟶ Y) :
    Prop :=
  -- A witness gives `f ≫ c = 0` and the colimit of the cokernel cofork.
  ∃ (h : f ≫ c = 0), Nonempty (IsColimit (CokernelCofork.ofπ c h))

-- Lean proof of the lemma that a cokernel is epi.
/-- Every cokernel is epi. -/
theorem isCokernel_epi
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y Z : C}
    {c : Y ⟶ Z}
    {f : X ⟶ Y}
    (hc : IsCokernel c f) :
    Epi c := by
  -- Unpack the zero condition and the colimit of the cokernel cofork.
  obtain ⟨h, ⟨hl⟩⟩ := hc
  -- For a cofork, the leg is epi when the cofork is a colimit.
  exact Cofork.IsColimit.epi hl

-- Lean proof: the chosen kernel is a kernel.
/-- The chosen kernel of `f` is a kernel of `f`. -/
theorem kernel_isKernel
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y : C}
    (f : X ⟶ Y)
    [HasKernel f] :
    IsKernel (kernel.ι f) f :=
  -- Package the kernel condition with its universal property.
  ⟨kernel.condition f, ⟨kernelIsKernel f⟩⟩

-- Lean proof: the chosen cokernel is a cokernel.
/-- The chosen cokernel of `f` is a cokernel of `f`. -/
theorem cokernel_isCokernel
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y : C}
    (f : X ⟶ Y)
    [HasCokernel f] :
    IsCokernel (cokernel.π f) f :=
  -- Package the cokernel condition with its universal property.
  ⟨cokernel.condition f, ⟨cokernelIsCokernel f⟩⟩

-- Lean proof of the equalizer-is-kernel lemma.
/-- In an Ab-category, the kernel of `f - g` is an equalizer of `f` and `g`,
and conversely the equalizer of `f` and `g` is a kernel of `f - g`. -/
theorem equalizer_is_kernel
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    {X Y : C}
    (f g : X ⟶ Y)
    [HasKernel (f - g)]
    [HasEqualizer f g] :
    Nonempty (IsLimit (forkOfKernelFork
      (KernelFork.ofι (kernel.ι (f - g))
        (kernel.condition (f - g))))) ∧
    Nonempty (IsLimit (kernelForkOfFork (equalizer.fork f g))) :=
  -- Transport the limit property from kernels to forks and back.
  ⟨⟨isLimitForkOfKernelFork (kernelIsKernel (f - g))⟩,
   ⟨isLimitKernelForkOfFork (limit.isLimit (parallelPair f g))⟩⟩

-- Lean proof of the canonical factorization in the lemma.
/-- The canonical factorization of an arrow through the kernel of its
cokernel. -/
theorem canonical_factorization
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y : C}
    (f : X ⟶ Y)
    [HasCokernel f]
    [HasKernel (cokernel.π f)] :
    IsKernel (kernel.ι (cokernel.π f)) (cokernel.π f) ∧
      kernel.lift (cokernel.π f) f (cokernel.condition f) ≫
        kernel.ι (cokernel.π f) = f :=
  -- The kernel property and the lift equation of the factorization.
  ⟨kernel_isKernel (cokernel.π f), kernel.lift_ι _ _ _⟩

-- Lean proof of the diagonal morphism in the lemma.
/-- Any kernel factorization `f = q' ≫ m'` of `f` factors uniquely through
the canonical factorization of `f`. -/
theorem canonical_factorization_diagonal
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y Z W : C}
    (f : X ⟶ Y)
    [HasCokernel f]
    [HasKernel (cokernel.π f)]
    (m' : Z ⟶ Y)
    (q' : X ⟶ Z)
    (hf : q' ≫ m' = f)
    (p' : Y ⟶ W)
    (hk' : IsKernel m' p') :
    ∃! t : kernel (cokernel.π f) ⟶ Z,
      kernel.ι (cokernel.π f) = t ≫ m' ∧
        q' = kernel.lift (cokernel.π f) f (cokernel.condition f) ≫ t := by
  -- Unpack the kernel property of `m'` with respect to `p'`.
  obtain ⟨h0, ⟨lim⟩⟩ := hk'
  -- `p'` kills `f`, because `f = q' ≫ m'` and `p'` kills `m'`.
  have hfp : f ≫ p' = 0 := by
    rw [← hf, Category.assoc, h0, comp_zero]
  -- The kernel of the cokernel of `f` is also killed by `p'`.
  have hm : kernel.ι (cokernel.π f) ≫ p' = 0 := by
    -- Rewrite `p'` as the composite through the cokernel of `f`.
    have hw : cokernel.π f ≫ cokernel.desc f p' hfp = p' :=
      cokernel.π_desc f p' hfp
    calc
      kernel.ι (cokernel.π f) ≫ p'
        = kernel.ι (cokernel.π f) ≫
            (cokernel.π f ≫ cokernel.desc f p' hfp) := by rw [hw]
      _ = (kernel.ι (cokernel.π f) ≫ cokernel.π f) ≫
            cokernel.desc f p' hfp := by rw [Category.assoc]
      _ = 0 := by rw [kernel.condition]; simp
  -- Lift the kernel leg through the limit fork of `m'`.
  let t : kernel (cokernel.π f) ⟶ Z :=
    (KernelFork.IsLimit.lift' lim (kernel.ι (cokernel.π f)) hm).1
  -- The lift satisfies `t ≫ m' = kernel.ι (cokernel.π f)`.
  have ht : t ≫ m' = kernel.ι (cokernel.π f) := by
    have := (KernelFork.IsLimit.lift' lim (kernel.ι (cokernel.π f)) hm).2
    simpa using this
  -- The first projection of the canonical factorization is `q'`.
  have hq : q' = kernel.lift (cokernel.π f) f (cokernel.condition f) ≫ t := by
    -- `m'` is monic, so cancel it on the right.
    haveI : Mono m' := isKernel_mono ⟨h0, ⟨lim⟩⟩
    apply (cancel_mono m').1
    calc
      q' ≫ m' = f := hf
      _ = kernel.lift (cokernel.π f) f (cokernel.condition f) ≫
            kernel.ι (cokernel.π f) := (kernel.lift_ι _ _ _).symm
      _ = kernel.lift (cokernel.π f) f (cokernel.condition f) ≫
            (t ≫ m') := by rw [ht]
      _ = (kernel.lift (cokernel.π f) f (cokernel.condition f) ≫ t) ≫
            m' := by rw [Category.assoc]
  -- Assemble `t` and prove its uniqueness.
  refine ⟨t, ⟨ht.symm, hq⟩, ?_⟩
  intro t' ⟨ht', _⟩
  -- Two maps equal after composing with the monic `m'` are equal.
  haveI : Mono m' := isKernel_mono ⟨h0, ⟨lim⟩⟩
  exact (cancel_mono m').1 (by rw [← ht', ht])

end CategoriesBook.Ch8
