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

Abelian categories: factorizations of arrows, exact pairs and exact functors.

Each declaration here matches a `\lean{...}` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch8

universe u v u' v'

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Preadditive

/-! ## 3. Abelian categories -/

-- Lean proof of the corollary that monic and epi implies isomorphism.
/-- In an abelian category, an arrow that is both monic and epi is an
isomorphism. -/
theorem mono_epi_isIso
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y : C}
    (f : X ⟶ Y)
    [Mono f]
    [Epi f] :
    IsIso f :=
  -- This is Mathlib's `isIso_of_mono_of_epi`.
  isIso_of_mono_of_epi f

-- Lean proof: condition (iv), every monic is a kernel.
/-- In an abelian category, every monic arrow is a kernel, here the kernel of
its cokernel. -/
theorem mono_isKernel_cokernel
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y : C}
    (f : X ⟶ Y)
    [Mono f] :
    IsKernel f (cokernel.π f) := by
  -- Use the zero condition of the cokernel and its colimit property.
  refine ⟨cokernel.condition f, ⟨?_⟩⟩
  exact Abelian.monoIsKernelOfCokernel
    (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
    (cokernelIsCokernel f)

-- Lean proof: condition (iv), every epi is a cokernel.
/-- In an abelian category, every epi arrow is a cokernel, here the cokernel
of its kernel. -/
theorem epi_isCokernel_kernel
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y : C}
    (f : X ⟶ Y)
    [Epi f] :
    IsCokernel f (kernel.ι f) := by
  -- Use the zero condition of the kernel and its limit property.
  refine ⟨kernel.condition f, ⟨?_⟩⟩
  exact Abelian.epiIsCokernelOfKernel
    (KernelFork.ofι (kernel.ι f) (kernel.condition f))
    (kernelIsKernel f)

-- Lean proof of the monic-epi factorization proposition.
/-- In an abelian category, each arrow factors as an epi followed by a mono,
with the mono the kernel of the cokernel of the arrow. -/
theorem epi_mono_factorization
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y : C}
    (f : X ⟶ Y) :
    Epi (Abelian.factorThruImage f) ∧ Mono (Abelian.image.ι f) ∧
      Abelian.factorThruImage f ≫ Abelian.image.ι f = f ∧
      IsKernel (Abelian.image.ι f) (cokernel.π f) := by
  -- The image map is epi, the image leg is mono, and they compose to `f`.
  refine ⟨inferInstance, inferInstance, Abelian.image.fac f, ?_⟩
  -- The image leg is the kernel of the cokernel.
  exact kernel_isKernel (cokernel.π f)

-- Lean proof of the coimage factorization in the proposition.
/-- In an abelian category, each arrow factors as the cokernel of its kernel
followed by a mono. -/
theorem coimage_factorization
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y : C}
    (f : X ⟶ Y) :
    Mono (Abelian.factorThruCoimage f) ∧ Epi (Abelian.coimage.π f) ∧
      Abelian.coimage.π f ≫ Abelian.factorThruCoimage f = f ∧
      IsCokernel (Abelian.coimage.π f) (kernel.ι f) := by
  -- The coimage map is mono, the coimage projection is epi, and they
  -- compose to `f`.
  refine ⟨inferInstance, inferInstance, Abelian.coimage.fac f, ?_⟩
  -- The coimage projection is the cokernel of the kernel.
  exact cokernel_isCokernel (kernel.ι f)

-- Lean proof of the factorization comparison in the proposition.
/-- Given a commutative square `g ≫ f' = f ≫ h` and a factorization
`f' = e' ≫ m'` with `e'` epi and `m'` mono, the comparison arrow from the
coimage of `f` to `Z'` exists and is unique. -/
theorem epi_mono_factorization_commutes
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y X' Y' Z' : C}
    (f : X ⟶ Y)
    (f' : X' ⟶ Y')
    (e' : X' ⟶ Z')
    (m' : Z' ⟶ Y')
    (hf' : e' ≫ m' = f')
    (_he' : Epi e')
    (hm' : Mono m')
    (g : X ⟶ X')
    (h : Y ⟶ Y')
    (sq : g ≫ f' = f ≫ h) :
    ∃! k : Abelian.coimage f ⟶ Z',
      g ≫ e' = Abelian.coimage.π f ≫ k ∧
      k ≫ m' = Abelian.factorThruCoimage f ≫ h := by
  -- `m'` is monic by hypothesis.
  haveI : Mono m' := hm'
  -- The map `g ≫ e'` is killed by the kernel of `f`.
  have kill : kernel.ι f ≫ (g ≫ e') = 0 := by
    apply (cancel_mono m').1
    rw [zero_comp]
    calc
      (kernel.ι f ≫ (g ≫ e')) ≫ m'
        = kernel.ι f ≫ (g ≫ (e' ≫ m')) := by
            simp only [Category.assoc]
      _ = kernel.ι f ≫ (g ≫ f') := by rw [hf']
      _ = kernel.ι f ≫ (f ≫ h) := by rw [sq]
      _ = (kernel.ι f ≫ f) ≫ h := by rw [Category.assoc]
      _ = 0 := by rw [kernel.condition, zero_comp]
  -- Factor `g ≫ e'` through the coimage of `f`.
  let k : Abelian.coimage f ⟶ Z' :=
    cokernel.desc (kernel.ι f) (g ≫ e') kill
  -- The first triangle commutes by the cokernel factorization.
  have h1 : g ≫ e' = Abelian.coimage.π f ≫ k := by
    simp [k, Abelian.coimage.π]
  -- The second triangle follows by cancelling the epi `coimage.π f`.
  have h2 : k ≫ m' = Abelian.factorThruCoimage f ≫ h := by
    apply (cancel_epi (Abelian.coimage.π f)).1
    calc
      Abelian.coimage.π f ≫ (k ≫ m')
        = (Abelian.coimage.π f ≫ k) ≫ m' := by rw [Category.assoc]
      _ = (g ≫ e') ≫ m' := by rw [← h1]
      _ = g ≫ (e' ≫ m') := by rw [Category.assoc]
      _ = g ≫ f' := by rw [hf']
      _ = f ≫ h := sq
      _ = (Abelian.coimage.π f ≫ Abelian.factorThruCoimage f) ≫ h := by
            rw [Abelian.coimage.fac]
      _ = Abelian.coimage.π f ≫ (Abelian.factorThruCoimage f ≫ h) := by
            rw [Category.assoc]
  -- Assemble `k` and prove its uniqueness.
  refine ⟨k, ⟨h1, h2⟩, ?_⟩
  intro k' ⟨hk'1, _⟩
  apply (cancel_epi (Abelian.coimage.π f)).1
  rw [← hk'1, h1]

-- Lean definition: exact pair.
/-- A composable pair `f, g` with `f ≫ g = 0` is exact at the middle object. -/
def IsExactAt
    {C : Type u}
    [Category.{v} C]
    [HasZeroMorphisms C]
    {X Y Z : C}
    (f : X ⟶ Y)
    (g : Y ⟶ Z)
    (h : f ≫ g = 0) :
    Prop :=
  -- Exactness is the Mathlib condition on the short complex `f, g`.
  (ShortComplex.mk f g h).Exact

-- Lean proof of the short exact kernel-cokernel characterization.
/-- A short complex is short exact exactly when its first arrow is a kernel of
the second and its second arrow is a cokernel of the first. -/
theorem shortExact_iff_kernel_cokernel
    {C : Type u}
    [Category.{v} C]
    [Abelian C]
    {X Y Z : C}
    {f : X ⟶ Y}
    {g : Y ⟶ Z}
    (h : f ≫ g = 0) :
    (ShortComplex.mk f g h).ShortExact ↔ IsKernel f g ∧ IsCokernel g f := by
  constructor
  · -- A short exact complex gives a kernel and a cokernel.
    intro hS
    exact ⟨⟨h, ⟨hS.fIsKernel⟩⟩, ⟨h, ⟨hS.gIsCokernel⟩⟩⟩
  · -- A kernel and a cokernel give a short exact complex.
    rintro ⟨⟨hk, ⟨hklim⟩⟩, ⟨hc, ⟨hclim⟩⟩⟩
    have hExact : (ShortComplex.mk f g h).Exact :=
      ShortComplex.exact_of_f_is_kernel _ hklim
    have hMono : Mono f := isKernel_mono ⟨hk, ⟨hklim⟩⟩
    have hEpi : Epi g := isCokernel_epi ⟨hc, ⟨hclim⟩⟩
    exact ShortComplex.ShortExact.mk' hExact hMono hEpi

-- Lean definition: exact functor.
/-- A functor between abelian categories is exact when it preserves all
finite limits and all finite colimits. -/
def IsExactFunctor
    {C : Type u}
    [Category.{v} C]
    {D : Type u'}
    [Category.{v'} D]
    (F : C ⥤ D) :
    Prop :=
  -- Exactness means preserving finite limits and finite colimits.
  PreservesFiniteLimits F ∧ PreservesFiniteColimits F

-- Lean proof: exact functors preserve short exact sequences.
/-- An additive exact functor preserves short exact sequences. -/
theorem exact_preserves_shortExact
    {C : Type u}
    [Category.{v} C]
    {D : Type u'}
    [Category.{v'} D]
    [Abelian C]
    [Abelian D]
    (F : C ⥤ D)
    [Functor.Additive F]
    (hF : IsExactFunctor F)
    (S : ShortComplex C)
    (hS : S.ShortExact) :
    (S.map F).ShortExact := by
  -- Use the two halves of exactness as local instances.
  let _ : PreservesFiniteLimits F := hF.1
  let _ : PreservesFiniteColimits F := hF.2
  exact hS.map_of_exact F

end CategoriesBook.Ch8
