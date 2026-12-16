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

Each declaration here matches a lean tag in the LaTeX chapter.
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

/-! ## 2. Additive categories -/

-- Lean proof of the zero-object proposition (initial iff terminal).
/-- In an Ab-category, an object is initial if and only if it is terminal. -/
theorem initial_iff_terminal
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    (z : C) :
    Nonempty (IsInitial z) ↔ Nonempty (IsTerminal z) := by
  constructor
  · -- An initial object has one endomorphism, so its identity is zero.
    rintro ⟨h⟩
    have h1 : (𝟙 z : z ⟶ z) = 0 := h.hom_ext (𝟙 z) 0
    -- A zero object is terminal.
    exact ⟨(IsZero.iff_id_eq_zero z).2 h1 |>.isTerminal⟩
  · -- The same argument shows that a terminal object is initial.
    rintro ⟨h⟩
    have h1 : (𝟙 z : z ⟶ z) = 0 := h.hom_ext (𝟙 z) 0
    exact ⟨(IsZero.iff_id_eq_zero z).2 h1 |>.isInitial⟩

-- Lean proof of the zero-object proposition (identity is zero).
/-- In an Ab-category, an object is a zero object exactly when its identity
arrow is the zero arrow. -/
theorem zero_object_iff_identity_zero
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    (z : C) :
    IsZero z ↔ ((𝟙 z : z ⟶ z) = 0) :=
  -- This is Mathlib's characterization of zero objects.
  IsZero.iff_id_eq_zero z

-- Lean definition: biproduct diagram.
/-- A biproduct diagram for two objects `a` and `b`, with middle object `c`. -/
structure BiproductDiagram
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    (a b c : C) where
  /-- The first projection from `c` to `a`. -/
  p1 : c ⟶ a
  /-- The second projection from `c` to `b`. -/
  p2 : c ⟶ b
  /-- The first inclusion from `a` to `c`. -/
  i1 : a ⟶ c
  /-- The second inclusion from `b` to `c`. -/
  i2 : b ⟶ c
  /-- The first inclusion followed by the first projection is the identity. -/
  p1_i1 : i1 ≫ p1 = 𝟙 a
  /-- The second inclusion followed by the second projection is the identity. -/
  p2_i2 : i2 ≫ p2 = 𝟙 b
  /-- The sum of the composites `p1 ≫ i1` and `p2 ≫ i2` is the identity. -/
  sum : p1 ≫ i1 + p2 ≫ i2 = 𝟙 c

-- Lean proof of the product-biproduct theorem.
/-- Two objects have a product if and only if they have a biproduct. -/
theorem hasBinaryProduct_iff_hasBinaryBiproduct
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    (X Y : C) :
    HasBinaryProduct X Y ↔ HasBinaryBiproduct X Y := by
  constructor
  · -- A binary product gives a binary biproduct in an Ab-category.
    intro h
    exact HasBinaryBiproduct.of_hasBinaryProduct X Y
  · -- A binary biproduct is in particular a binary product.
    intro h
    have := h
    exact inferInstance

-- Lean proof of the sum-via-biproduct proposition.
/-- The sum of two parallel arrows is the composite of the diagonal, the
binary biproduct of the arrows, and the codiagonal. -/
theorem add_eq_biprod_diag
    {C : Type u}
    [Category.{v} C]
    [Preadditive C]
    [HasBinaryBiproducts C]
    {X Y : C}
    (f g : X ⟶ Y) :
    f + g = biprod.lift (𝟙 X) (𝟙 X) ≫ biprod.map f g ≫
      biprod.desc (𝟙 Y) (𝟙 Y) := by
  -- Expand the lift, map and desc of the biproduct.
  rw [biprod.lift_eq, biprod.map_eq, biprod.desc_eq]
  -- Simplify the biproduct identities to the sum `f + g`.
  simp only [Category.id_comp, Category.comp_id, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add, biprod.inl_fst,
    biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
    biprod.inl_fst_assoc, biprod.inl_snd_assoc,
    biprod.inr_fst_assoc, biprod.inr_snd_assoc,
    zero_comp, comp_zero, zero_add, add_zero, add_comm]

-- Lean proof of the additive-functor-biproduct proposition.
/-- A functor between Ab-categories is additive if and only if it preserves
zero arrows and binary biproducts. -/
theorem additive_iff_preserves_binary_biproducts
    {C : Type u}
    [Category.{v} C]
    {D : Type u'}
    [Category.{v'} D]
    [Preadditive C]
    [Preadditive D]
    [HasBinaryBiproducts C]
    (F : C ⥤ D)
    [Functor.PreservesZeroMorphisms F] :
    Functor.Additive F ↔ PreservesBinaryBiproducts F := by
  constructor
  · -- An additive functor preserves binary biproducts.
    intro hF
    let _ : Functor.Additive F := hF
    exact preservesBinaryBiproducts_of_preservesBiproducts F
  · -- A functor that preserves binary biproducts is additive.
    intro hF
    let _ : PreservesBinaryBiproducts F := hF
    exact Functor.additive_of_preservesBinaryBiproducts F

-- Lean definition: abelian category.
/-- A category is abelian when it carries an abelian category structure. -/
def IsAbelianCategory
    (C : Type u)
    [Category.{v} C] :
    Prop :=
  -- We only need the existence of an `Abelian C` instance.
  Nonempty (Abelian C)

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
