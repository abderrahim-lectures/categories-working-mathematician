import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.Hom
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.EpiMono
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Categories for the Working Mathematician — Chapter II, Lean companion

Each declaration matches a `\lean{...}` tag in the LaTeX chapter:
the definitions, the examples, and the propositions with their proofs.
-/

namespace CategoriesBook.Ch2

universe u v

open CategoryTheory Opposite

/-! ## 1. Duality -/

/-- Dual of "f is monic": `f.op` is epi. -/
theorem mono_op_iff_epi {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    Mono f.op ↔ Epi f := by
  constructor
  · intro h
    have h' : Epi f.op.unop := CategoryTheory.unop_epi_of_mono f.op
    have hf : f.op.unop = f := Quiver.Hom.unop_op f
    rw [hf] at h'
    exact h'
  · intro h
    exact CategoryTheory.op_mono_of_epi f

/-- Dual of "f is epi": `f.op` is monic. -/
theorem epi_op_iff_mono {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    Epi f.op ↔ Mono f :=
  CategoryTheory.op_epi_iff f

/-- The dual of the dual is the original category, up to equivalence. -/
def doubleOppositeEquivalence (C : Type u) [Category.{v} C] :
    Cᵒᵖᵒᵖ ≌ C :=
  CategoryTheory.opOpEquivalence C

/-! ## 2. Contravariance and Opposites -/

/-- The opposite category `Cᵒᵖ` of a category `C`. -/
abbrev oppositeCategory (C : Type u) [Category.{v} C] := Cᵒᵖ

/-- A functor `F : C ⥤ D` induces a functor `F.op : Cᵒᵖ ⥤ Dᵒᵖ`. -/
def oppositeFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : Cᵒᵖ ⥤ Dᵒᵖ :=
  F.op

/-- A contravariant functor on `C` with values in `B`, written as a functor `Cᵒᵖ ⥤ B`. -/
abbrev contravariantFunctor (C B : Type u) [Category.{v} C] [Category.{v} B] :=
  Cᵒᵖ ⥤ B

/-- The hom pairing `Cᵒᵖ × C ⥤ Type v`, contravariant in the first and covariant in the second. -/
def homBifunctor (C : Type u) [Category.{v} C] : Cᵒᵖ × C ⥤ Type v :=
  CategoryTheory.Functor.hom C

/-- The covariant hom-functor `C(a, -)` for a fixed object `a`. -/
def homCovariant (C : Type u) [Category.{v} C] (a : C) : C ⥤ Type v :=
  CategoryTheory.Prod.sectR (Opposite.op a) C ⋙ CategoryTheory.Functor.hom C

/-- The contravariant hom-functor `C(-, b)`, written as a functor on `Cᵒᵖ`. -/
def homContravariant (C : Type u) [Category.{v} C] (b : C) : Cᵒᵖ ⥤ Type v :=
  CategoryTheory.Prod.sectL Cᵒᵖ b ⋙ CategoryTheory.Functor.hom C

/-- The contravariant power-set functor on types. -/
def contravariantPowerSet : (Type u)ᵒᵖ ⥤ Type u where
  obj X := Set X.unop
  map {X Y} f := ↾(fun S : Set X.unop => f.unop ⁻¹' S)
  map_id X := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext S
    ext x
    exact Iff.rfl
  map_comp {X Y Z} f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext S
    ext x
    rw [unop_comp]
    exact Iff.rfl

/-! ## 3. Products of Categories -/

/-- The product category `B × C`. -/
@[instance_reducible]
def productCategory (B C : Type u) [Category.{v} B] [Category.{v} C] :
    Category.{max v v} (B × C) :=
  inferInstance

/-- The first projection `B × C ⥤ B`. -/
def prodFst (B C : Type u) [Category.{v} B] [Category.{v} C] :
    B × C ⥤ B :=
  CategoryTheory.Prod.fst B C

/-- The second projection `B × C ⥤ C`. -/
def prodSnd (B C : Type u) [Category.{v} B] [Category.{v} C] :
    B × C ⥤ C :=
  CategoryTheory.Prod.snd B C

/-- The functor `D ⥤ B × C` determined by `R : D ⥤ B` and `T : D ⥤ C`. -/
def prodLift {D B C : Type u} [Category.{v} D] [Category.{v} B] [Category.{v} C]
    (R : D ⥤ B) (T : D ⥤ C) : D ⥤ B × C :=
  R.prod' T

/-- The product projections satisfy the universal property of Mac Lane, II.3, (2). -/
theorem prodLift_unique {D B C : Type u} [Category.{v} D] [Category.{v} B] [Category.{v} C]
    (F : D ⥤ B × C) (R : D ⥤ B) (T : D ⥤ C)
    (hP : F ⋙ prodFst B C = R) (hQ : F ⋙ prodSnd B C = T) :
    F = prodLift R T := by
  cases hP
  cases hQ
  apply Functor.hext
  · intro X
    exact Prod.eta _
  · intro X Y f
    apply heq_of_eq
    apply Prod.hom_ext <;> rfl

/-- The product `U × V` of two functors. -/
def functorProd {B B' C C' : Type u}
    [Category.{v} B] [Category.{v} B'] [Category.{v} C] [Category.{v} C']
    (U : B ⥤ B') (V : C ⥤ C') : B × C ⥤ B' × C' :=
  U.prod V

-- Mac Lane, II.3, Proposition 1. `bifunctor_comm` proves the necessity of
-- condition (4) for a bifunctor `S`; `bifunctor_of_families` constructs `S`
-- from families satisfying the condition.
/-- Proposition 1 (commutativity condition) for a bifunctor `S : B × C ⥤ D`. -/
theorem bifunctor_comm {B C D : Type u} [Category.{v} B] [Category.{v} C] [Category.{v} D]
    (S : B × C ⥤ D) {b b' : B} {c c' : C} (f : b ⟶ b') (g : c ⟶ c') :
    S.map (Prod.mkHom f (𝟙 c)) ≫ S.map (Prod.mkHom (𝟙 b') g) =
      S.map (Prod.mkHom (𝟙 b) g) ≫ S.map (Prod.mkHom f (𝟙 c')) := by
  have h : Prod.mkHom f (𝟙 c) ≫ Prod.mkHom (𝟙 b') g =
      Prod.mkHom (𝟙 b) g ≫ Prod.mkHom f (𝟙 c') := by
    apply Prod.hom_ext
    · calc f ≫ 𝟙 b' = f := Category.comp_id f
        _ = 𝟙 b ≫ f := (Category.id_comp f).symm
    · calc 𝟙 c ≫ g = g := Category.id_comp g
        _ = g ≫ 𝟙 c' := (Category.comp_id g).symm
  rw [← S.map_comp, ← S.map_comp, h]

private noncomputable def bifunctorAlpha {B C D : Type u} [Category.{v} B] [Category.{v} C]
    [Category.{v} D]
    (L : C → (B ⥤ D)) (M : B → (C ⥤ D))
    (hobj : ∀ (b : B) (c : C), (L c).obj b = (M b).obj c)
    {c c' : C} (g : c ⟶ c') (b : B) :
    (L c).obj b ⟶ (L c').obj b :=
  eqToHom (hobj b c) ≫ (M b).map g ≫ eqToHom (hobj b c').symm

private lemma bifunctorAlpha_comp {B C D : Type u} [Category.{v} B] [Category.{v} C]
    [Category.{v} D]
    (L : C → (B ⥤ D)) (M : B → (C ⥤ D))
    (hobj : ∀ (b : B) (c : C), (L c).obj b = (M b).obj c)
    {c c' c'' : C} (g : c ⟶ c') (g' : c' ⟶ c'') (b : B) :
    bifunctorAlpha L M hobj g b ≫ bifunctorAlpha L M hobj g' b =
      bifunctorAlpha L M hobj (g ≫ g') b := by
  simp [bifunctorAlpha, Category.assoc, CategoryTheory.Functor.map_comp]

private noncomputable def bifunctorAux {B C D : Type u} [Category.{v} B] [Category.{v} C]
    [Category.{v} D]
    (L : C → (B ⥤ D)) (M : B → (C ⥤ D))
    (hobj : ∀ (b : B) (c : C), (L c).obj b = (M b).obj c)
    (hcomm : ∀ {b b' : B} {c c' : C} (f : b ⟶ b') (g : c ⟶ c'),
      (L c).map f ≫ bifunctorAlpha L M hobj g b'
        = bifunctorAlpha L M hobj g b ≫ (L c').map f) :
    B × C ⥤ D where
  obj X := (L X.2).obj X.1
  map {X Y} h := bifunctorAlpha L M hobj h.2 X.1 ≫ (L Y.2).map h.1
  map_id X := by
    simp [bifunctorAlpha]
  map_comp {X Y Z} h k := by
    dsimp
    rw [CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    conv_rhs =>
      rw [← Category.assoc ((L Y.2).map h.1) (bifunctorAlpha L M hobj k.2 Y.1)
        ((L Z.2).map k.1)]
      rw [hcomm h.1 k.2]
      rw [Category.assoc]
    rw [← Category.assoc (bifunctorAlpha L M hobj h.2 X.1)
      (bifunctorAlpha L M hobj k.2 X.1) (((L Z.2).map h.1) ≫ ((L Z.2).map k.1))]
    rw [← bifunctorAlpha_comp L M hobj h.2 k.2 X.1]

/-- Proposition 1, converse direction: families `L_c` and `M_b` with compatible
objects and satisfying condition (4) define a bifunctor with the given restrictions. -/
theorem bifunctor_of_families {B C D : Type u} [Category.{v} B] [Category.{v} C]
    [Category.{v} D]
    (L : C → (B ⥤ D)) (M : B → (C ⥤ D))
    (hobj : ∀ (b : B) (c : C), (L c).obj b = (M b).obj c)
    (hcomm : ∀ {b b' : B} {c c' : C} (f : b ⟶ b') (g : c ⟶ c'),
      (L c).map f ≫ eqToHom (hobj b' c) ≫ (M b').map g ≫ eqToHom (hobj b' c').symm
        = eqToHom (hobj b c) ≫ (M b).map g ≫ eqToHom (hobj b c').symm ≫ (L c').map f) :
    ∃ S : B × C ⥤ D,
      (∀ c, CategoryTheory.Functor.comp (CategoryTheory.Prod.sectL B c) S = L c) ∧
      (∀ b, CategoryTheory.Functor.comp (CategoryTheory.Prod.sectR b C) S = M b) := by
  have hc : ∀ {b b' : B} {c c' : C} (f : b ⟶ b') (g : c ⟶ c'),
      (L c).map f ≫ bifunctorAlpha L M hobj g b'
        = bifunctorAlpha L M hobj g b ≫ (L c').map f := by
    intro b b' c c' f g
    simpa [bifunctorAlpha] using hcomm f g
  refine ⟨bifunctorAux L M hobj hc, ?_, ?_⟩
  · intro c
    apply Functor.hext
    · intro b; rfl
    · intro b b' f
      apply heq_of_eq
      dsimp [bifunctorAux, bifunctorAlpha, CategoryTheory.Prod.sectL]
      simp
  · intro b
    apply Functor.hext
    · intro c; exact hobj b c
    · intro c c' g
      dsimp [bifunctorAux, bifunctorAlpha, CategoryTheory.Prod.sectR]
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact (conj_eqToHom_iff_heq _ _ (hobj b c) (hobj b c')).mp rfl

-- Mac Lane, II.3, Proposition 2: the converse direction is checked by
-- `natTrans_natural_left` and `natTrans_natural_right` below.
/-- Proposition 2: naturality in each variable gives a natural transformation of bifunctors. -/
def bifunctorNatTrans {B C D : Type u} [Category.{v} B] [Category.{v} C] [Category.{v} D]
    {S S' : B × C ⥤ D}
    (α : ∀ (b : B) (c : C), S.obj (b, c) ⟶ S'.obj (b, c))
    (h_b : ∀ (c : C) {b b' : B} (f : b ⟶ b'),
      S.map (Prod.mkHom f (𝟙 c)) ≫ α b' c = α b c ≫ S'.map (Prod.mkHom f (𝟙 c)))
    (h_c : ∀ (b : B) {c c' : C} (g : c ⟶ c'),
      S.map (Prod.mkHom (𝟙 b) g) ≫ α b c' = α b c ≫ S'.map (Prod.mkHom (𝟙 b) g)) :
    S ⟶ S' where
  app X := α X.1 X.2
  naturality {X Y} f := by
    have hfac : Prod.mkHom f.1 (𝟙 X.2) ≫ Prod.mkHom (𝟙 Y.1) f.2 = f := by
      apply Prod.hom_ext
      · exact Category.comp_id f.1
      · exact Category.id_comp f.2
    have hS : S.map f = S.map (Prod.mkHom f.1 (𝟙 X.2)) ≫ S.map (Prod.mkHom (𝟙 Y.1) f.2) := by
      rw [← S.map_comp, hfac]
    have hS' : S'.map f = S'.map (Prod.mkHom f.1 (𝟙 X.2)) ≫ S'.map (Prod.mkHom (𝟙 Y.1) f.2) := by
      rw [← S'.map_comp, hfac]
    rw [hS, Category.assoc, h_c Y.1 f.2, ← Category.assoc, h_b X.2 f.1,
      Category.assoc, ← hS']

/-- Naturality in the first variable of a natural transformation of bifunctors. -/
theorem natTrans_natural_left {B C D : Type u} [Category.{v} B] [Category.{v} C] [Category.{v} D]
    {S S' : B × C ⥤ D} (α : S ⟶ S') (c : C) {b b' : B} (f : b ⟶ b') :
    S.map (Prod.mkHom f (𝟙 c)) ≫ α.app (b', c) =
      α.app (b, c) ≫ S'.map (Prod.mkHom f (𝟙 c)) :=
  α.naturality (Prod.mkHom f (𝟙 c))

/-- Naturality in the second variable of a natural transformation of bifunctors. -/
theorem natTrans_natural_right {B C D : Type u} [Category.{v} B] [Category.{v} C] [Category.{v} D]
    {S S' : B × C ⥤ D} (α : S ⟶ S') (b : B) {c c' : C} (g : c ⟶ c') :
    S.map (Prod.mkHom (𝟙 b) g) ≫ α.app (b, c') =
      α.app (b, c) ≫ S'.map (Prod.mkHom (𝟙 b) g) :=
  α.naturality (Prod.mkHom (𝟙 b) g)

-- Mac Lane states an isomorphism `(B × C)^op ≅ B^op × C^op`; Mathlib
-- provides this equivalence of categories.
/-- The opposite of a product is equivalent to the product of the opposites. -/
def productOpEquivalence (B C : Type u) [Category.{v} B] [Category.{v} C] :
    (B × C)ᵒᵖ ≌ Bᵒᵖ × Cᵒᵖ :=
  CategoryTheory.prodOpEquiv B C

/-! ## 4. Functor Categories -/

/-- The functor category `C ⥤ D` has functors as objects and natural transformations as arrows. -/
@[instance_reducible]
def functorCategory (C D : Type u) [Category.{v} C] [Category.{v} D] :
    Category.{max u v} (C ⥤ D) :=
  inferInstance

/-- Vertical composition of natural transformations, written `τ · σ` by Mac Lane. -/
def natTransComp {C D : Type u} [Category.{v} C] [Category.{v} D]
    {R S T : C ⥤ D} (σ : R ⟶ S) (τ : S ⟶ T) : R ⟶ T :=
  σ ≫ τ

/-- The components of a vertical composite. -/
theorem natTransComp_app {C D : Type u} [Category.{v} C] [Category.{v} D]
    {R S T : C ⥤ D} (σ : R ⟶ S) (τ : S ⟶ T) (c : C) :
    (natTransComp σ τ).app c = σ.app c ≫ τ.app c :=
  rfl

/-- The category of arrows `B^2` of a category `B`. -/
def arrowCategory (B : Type u) [Category.{v} B] :=
  CategoryTheory.Arrow B

/-- The functor `F^G : B^C → B'^C'` induced by `F : B ⥤ B'` and `G : C' ⥤ C`. -/
def functorCategoryMap {B B' C C' : Type u}
    [Category.{v} B] [Category.{v} B'] [Category.{v} C] [Category.{v} C']
    (F : B ⥤ B') (G : C' ⥤ C) : (C ⥤ B) ⥤ (C' ⥤ B') where
  obj S := G ⋙ S ⋙ F
  map τ := Functor.whiskerLeft G (Functor.whiskerRight τ F)

/-! ## 5. The Category of All Categories -/

/-- Horizontal composition of natural transformations. -/
def natTransHcomp {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {S T : C ⥤ D} {S' T' : D ⥤ E}
    (τ : S ⟶ T) (τ' : S' ⟶ T') : S ⋙ S' ⟶ T ⋙ T' :=
  CategoryTheory.NatTrans.hcomp τ τ'

/-- Formula (2) for the component of a horizontal composite. -/
theorem natTransHcomp_app {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {S T : C ⥤ D} {S' T' : D ⥤ E}
    (τ : S ⟶ T) (τ' : S' ⟶ T') (c : C) :
    (natTransHcomp τ τ').app c = τ'.app (S.obj c) ≫ T'.map (τ.app c) :=
  rfl

/-- The second expression for the component of a horizontal composite. -/
theorem natTransHcomp_app' {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {S T : C ⥤ D} {S' T' : D ⥤ E}
    (τ : S ⟶ T) (τ' : S' ⟶ T') (c : C) :
    (natTransHcomp τ τ').app c = S'.map (τ.app c) ≫ τ'.app (T.obj c) := by
  rw [natTransHcomp_app]
  exact (τ'.naturality (τ.app c)).symm

/-- The interchange law (5), Theorem 1. -/
theorem interchange {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {R S T : C ⥤ D} {R' S' T' : D ⥤ E}
    (σ : R ⟶ S) (τ : S ⟶ T) (σ' : R' ⟶ S') (τ' : S' ⟶ T') :
    natTransHcomp (σ ≫ τ) (σ' ≫ τ') =
      natTransHcomp σ σ' ≫ natTransHcomp τ τ' :=
  CategoryTheory.NatTrans.exchange σ τ σ' τ'

/-! ## 6. Comma Categories -/

/-- The comma category `(T ↓ S)` for functors `T : E ⥤ C` and `S : D ⥤ C`. -/
abbrev commaCategory {E D C : Type u} [Category.{v} E] [Category.{v} D] [Category.{v} C]
    (T : E ⥤ C) (S : D ⥤ C) :=
  CategoryTheory.Comma T S

/-- The first projection from a comma category. -/
def commaFst {E D C : Type u} [Category.{v} E] [Category.{v} D] [Category.{v} C]
    (T : E ⥤ C) (S : D ⥤ C) : commaCategory T S ⥤ E :=
  CategoryTheory.Comma.fst T S

/-- The second projection from a comma category. -/
def commaSnd {E D C : Type u} [Category.{v} E] [Category.{v} D] [Category.{v} C]
    (T : E ⥤ C) (S : D ⥤ C) : commaCategory T S ⥤ D :=
  CategoryTheory.Comma.snd T S

/-- The natural transformation whose components are the arrows defining objects of the comma category. -/
def commaNatTrans {E D C : Type u} [Category.{v} E] [Category.{v} D] [Category.{v} C]
    (T : E ⥤ C) (S : D ⥤ C) :
    commaFst T S ⋙ T ⟶ commaSnd T S ⋙ S :=
  CategoryTheory.Comma.natTrans T S

/-- The category `(b ↓ C)` of objects under `b`. -/
def objectsUnder (C : Type u) [Category.{v} C] (b : C) :=
  CategoryTheory.Under b

/-- The category `(C ↓ a)` of objects over `a`. -/
def objectsOver (C : Type u) [Category.{v} C] (a : C) :=
  CategoryTheory.Over a

/-- The category `(b ↓ S)` of objects `S`-under `b`. -/
def objectsUnderFunctor {D C : Type u} [Category.{v} D] [Category.{v} C]
    (b : C) (S : D ⥤ C) :=
  CategoryTheory.StructuredArrow b S

/-- The category `(T ↓ a)` of objects `T`-over `a`. -/
def objectsOverFunctor {E C : Type u} [Category.{v} E] [Category.{v} C]
    (T : E ⥤ C) (a : C) :=
  CategoryTheory.CostructuredArrow T a

/-! ## 7. Graphs and Free Categories -/

/-- A morphism of graphs is a `Prefunctor` between the underlying quivers. -/
abbrev graphMorphism (V W : Type u) [Quiver.{v} V] [Quiver.{v} W] :=
  V ⥤q W

/-- The free category on a graph (quiver) `V`: arrows are paths of `V`. -/
abbrev freeCategory (V : Type u) [Quiver.{v} V] :=
  CategoryTheory.Paths V

/-- The inclusion of a graph into its free category. -/
def freeCategoryInclusion (V : Type u) [Quiver.{v} V] :
    V ⥤q freeCategory V :=
  CategoryTheory.Paths.of V

/-- The unique functor from the free category extending a graph morphism. -/
def freeCategoryLift {V : Type u} [Quiver.{v} V] {C : Type u} [Category.{v} C]
    (φ : V ⥤q C) : freeCategory V ⥤ C :=
  CategoryTheory.Paths.lift φ

/-- The universal property of the free category: the lift restricts to the given graph morphism. -/
theorem freeCategoryLift_spec {V : Type u} [Quiver.{v} V] {C : Type u} [Category.{v} C]
    (φ : V ⥤q C) :
    freeCategoryInclusion V ⋙q (freeCategoryLift φ).toPrefunctor = φ :=
  CategoryTheory.Paths.lift_spec φ

/-- Uniqueness in the universal property of the free category. -/
theorem freeCategoryLift_unique {V : Type u} [Quiver.{v} V] {C : Type u} [Category.{v} C]
    (φ : V ⥤q C) (Φ : freeCategory V ⥤ C)
    (hΦ : freeCategoryInclusion V ⋙q Φ.toPrefunctor = φ) :
    Φ = freeCategoryLift φ :=
  CategoryTheory.Paths.lift_unique φ Φ hΦ

/-- The unit of the free monoid on a set `X`. -/
def freeMonoidUnit (X : Type u) : X → FreeMonoid X :=
  FreeMonoid.of

/-- The monoid homomorphism extending a function from `X` to a monoid `M`. -/
def freeMonoidLift {X M : Type u} [Monoid M] (f : X → M) :
    FreeMonoid X →* M :=
  FreeMonoid.lift f

/-- The lift of a function to the free monoid restricts to the function. -/
theorem freeMonoidLift_spec {X M : Type u} [Monoid M] (f : X → M) (x : X) :
    freeMonoidLift f (freeMonoidUnit X x) = f x :=
  rfl

/-- Every monoid homomorphism from a free monoid is determined by its values on generators. -/
theorem freeMonoidLift_unique {X M : Type u} [Monoid M] (f : X → M)
    (g : FreeMonoid X →* M) (h : ∀ x : X, g (freeMonoidUnit X x) = f x) :
    g = freeMonoidLift f := by
  apply MonoidHom.ext
  intro w
  induction w using FreeMonoid.inductionOn with
  | one => exact g.map_one.trans (freeMonoidLift f).map_one.symm
  | of x => exact h x
  | mul a b ha hb =>
      calc
        g (a * b) = g a * g b := g.map_mul a b
        _ = freeMonoidLift f a * freeMonoidLift f b := by rw [ha, hb]
        _ = freeMonoidLift f (a * b) := ((freeMonoidLift f).map_mul a b).symm

/-! ## 8. Quotient Categories -/

/-- A relation on hom-sets is a congruence when it is an equivalence preserved by composition. -/
def isCongruence {C : Type u} [Category.{v} C] (r : HomRel C) : Prop :=
  CategoryTheory.Congruence r

/-- The quotient category of `C` by a relation `r` on each hom-set. -/
abbrev quotientCategory {C : Type u} [Category.{v} C] (r : HomRel C) :=
  CategoryTheory.Quotient r

/-- The universal functor `Q_R : C ⥤ C/R`. -/
def quotientFunctor {C : Type u} [Category.{v} C] (r : HomRel C) :
    C ⥤ quotientCategory r :=
  CategoryTheory.Quotient.functor r

/-- The quotient functor is a bijection on objects. -/
theorem quotientFunctor_obj_bijective {C : Type u} [Category.{v} C] (r : HomRel C) :
    Function.Bijective (quotientFunctor r).obj := by
  constructor
  · intro a b h
    exact congrArg CategoryTheory.Quotient.as h
  · intro y
    cases y with
    | mk a => exact ⟨a, rfl⟩

/-- The quotient functor identifies related arrows. -/
theorem quotientFunctor_sound {C : Type u} [Category.{v} C] (r : HomRel C)
    {a b : C} {f f' : a ⟶ b} (h : r f f') :
    (quotientFunctor r).map f = (quotientFunctor r).map f' :=
  CategoryTheory.Quotient.sound r h

/-- The functor on the quotient induced by a functor that respects the relation. -/
def quotientLift {C D : Type u} [Category.{v} C] [Category.{v} D]
    (r : HomRel C) (F : C ⥤ D)
    (H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ → F.map f₁ = F.map f₂) :
    quotientCategory r ⥤ D :=
  CategoryTheory.Quotient.lift r F H

/-- The induced functor satisfies `H' ∘ Q_R = H`. -/
theorem quotientLift_spec {C D : Type u} [Category.{v} C] [Category.{v} D]
    (r : HomRel C) (F : C ⥤ D)
    (H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ → F.map f₁ = F.map f₂) :
    quotientFunctor r ⋙ quotientLift r F H = F :=
  CategoryTheory.Quotient.lift_spec r F H

/-- Uniqueness of the induced functor. -/
theorem quotientLift_unique {C D : Type u} [Category.{v} C] [Category.{v} D]
    (r : HomRel C) (F : C ⥤ D)
    (H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ → F.map f₁ = F.map f₂)
    (Φ : quotientCategory r ⥤ D)
    (hΦ : quotientFunctor r ⋙ Φ = F) :
    Φ = quotientLift r F H :=
  CategoryTheory.Quotient.lift_unique r F H Φ hΦ

/-- For a congruence, the quotient identifies exactly the related arrows. -/
theorem quotientFunctor_map_eq_iff {C : Type u} [Category.{v} C]
    (r : HomRel C) [CategoryTheory.Congruence r] {X Y : C} (f f' : X ⟶ Y) :
    (quotientFunctor r).map f = (quotientFunctor r).map f' ↔ r f f' :=
  CategoryTheory.Quotient.functor_map_eq_iff r f f'

end CategoriesBook.Ch2
