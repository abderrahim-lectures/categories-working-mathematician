import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Categories for the Working Mathematician — Chapter IX, Lean companion

Dinatural transformations, wedges, ends and coends.

Each declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

noncomputable section

namespace CategoriesBook.Ch9

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u₁ v₁ u₂ v₂

/-! ## 4. Diagonal naturality -/

-- Lean definition: dinatural transformation (Definition 9.4.1).
/-- A dinatural transformation between two bifunctors `Cᵒᵖ ⥤ C ⥤ D`. -/
structure DinaturalTransformation
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S T : Cᵒᵖ ⥤ C ⥤ D) where
  /-- The component at an object `c`. -/
  app
      (c : C) :
      (S.obj (op c)).obj c ⟶ (T.obj (op c)).obj c
  /-- The hexagon condition for every arrow `f : a ⟶ b`. -/
  dinaturality
      {a b : C}
      (f : a ⟶ b) :
      ((S.map f.op).app a ≫ app a) ≫ (T.obj (op a)).map f =
        ((S.obj (op b)).map f ≫ app b) ≫ (T.map f.op).app b

-- Lean proof of Lemma 9.4.2.
/-- The diagonal components of a natural transformation form a dinatural
transformation. -/
def dinaturalOfNatural
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    {S T : Cᵒᵖ ⥤ C ⥤ D}
    (τ : S ⟶ T) :
    DinaturalTransformation S T where
  -- Read the component of `τ` at `c`.
  app c := (τ.app (op c)).app c
  dinaturality {a b} f := by
    -- The naturality square of `τ` at `f.op`, evaluated at `b`.
    have hτ :
        (S.map f.op).app b ≫ (τ.app (op a)).app b =
          (τ.app (op b)).app b ≫ (T.map f.op).app b := by
      have h := congrArg (fun α : S.obj (op b) ⟶ T.obj (op a) => α.app b)
        (NatTrans.naturality τ f.op)
      rw [NatTrans.comp_app, NatTrans.comp_app] at h
      exact h
    -- Rewrite both sides with associativity and the naturality squares.
    calc
      ((S.map f.op).app a ≫ (τ.app (op a)).app a) ≫ (T.obj (op a)).map f
          = (S.map f.op).app a ≫
              ((τ.app (op a)).app a ≫ (T.obj (op a)).map f) := by
              rw [Category.assoc]
      _ = (S.map f.op).app a ≫
              ((S.obj (op a)).map f ≫ (τ.app (op a)).app b) := by
              rw [← NatTrans.naturality (τ.app (op a)) f]
      _ = ((S.map f.op).app a ≫ (S.obj (op a)).map f) ≫
              (τ.app (op a)).app b := by
              rw [Category.assoc]
      _ = ((S.obj (op b)).map f ≫ (S.map f.op).app b) ≫
              (τ.app (op a)).app b := by
              rw [← NatTrans.naturality (S.map f.op) f]
      _ = (S.obj (op b)).map f ≫
              ((S.map f.op).app b ≫ (τ.app (op a)).app b) := by
              rw [Category.assoc]
      _ = (S.obj (op b)).map f ≫
              ((τ.app (op b)).app b ≫ (T.map f.op).app b) := by
              rw [hτ]
      _ = ((S.obj (op b)).map f ≫ (τ.app (op b)).app b) ≫
              (T.map f.op).app b := by
              rw [← Category.assoc]

-- Lean definition: wedge from a constant object (Definition 9.4.3).
/-- A wedge from a constant object `e` to a bifunctor `S`, in Mac Lane's
sense. -/
def IsWedge
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    {e : D}
    (ω : ∀ c : C, e ⟶ (S.obj (op c)).obj c) :
    Prop :=
  -- The two ways around the square for every arrow `f : a ⟶ b` agree.
  ∀ {a b : C} (f : a ⟶ b),
    ω a ≫ (S.obj (op a)).map f = ω b ≫ (S.map f.op).app b

/-! ## 5. Ends -/

-- Lean definition: end (Definition 9.5.1).
/-- An end of `S` is a universal wedge from a constant object `e` to `S`. -/
def IsEnd
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    (e : D)
    (ω : ∀ c : C, e ⟶ (S.obj (op c)).obj c) :
    Prop :=
  IsWedge S ω ∧
    ∀ {x : D} (β : ∀ c : C, x ⟶ (S.obj (op c)).obj c),
      IsWedge S β → ∃! h : x ⟶ e, ∀ c : C, h ≫ ω c = β c

-- Lean proof: the end construction satisfies Definition 9.5.1.
/-- The multiequalizer construction of an end satisfies the universal
property. -/
theorem end_isEnd
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    [HasEnd S] :
    IsEnd S (end_ S) (end_.π S) := by
  -- The wedge condition gives the first part of the universal property.
  refine ⟨fun {a b} f => end_.condition S f, ?_⟩
  intro x β hβ
  -- Restate `hβ` with the indices explicit, as `end_.lift` expects.
  let hβ' : ∀ ⦃i j : C⦄ (g : i ⟶ j),
      β i ≫ (S.obj (op i)).map g = β j ≫ (S.map g.op).app j :=
    fun {_ _} g => hβ g
  -- The lift and its projection give the required universal arrow.
  refine ⟨end_.lift β hβ', end_.lift_π β hβ', ?_⟩
  intro h hh
  -- Two maps out of the end are equal if their components are equal.
  apply end_.hom_ext
  intro c
  exact (hh c).trans (end_.lift_π β hβ' c).symm

/-! ## 6. Coends -/

-- Lean definition: wedge to a constant object (Definition 9.6.1).
/-- A wedge from a bifunctor `S` to a constant object `e` (a cowedge). -/
def IsCowedge
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    {e : D}
    (ζ : ∀ c : C, (S.obj (op c)).obj c ⟶ e) :
    Prop :=
  -- The two ways around the square for every arrow `f : a ⟶ b` agree.
  ∀ {a b : C} (f : a ⟶ b),
    (S.map f.op).app a ≫ ζ a = (S.obj (op b)).map f ≫ ζ b

-- Lean definition: coend (Definition 9.6.2).
/-- A coend of `S` is a universal wedge from `S` to a constant object `e`. -/
def IsCoend
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    (e : D)
    (ζ : ∀ c : C, (S.obj (op c)).obj c ⟶ e) :
    Prop :=
  IsCowedge S ζ ∧
    ∀ {x : D} (β : ∀ c : C, (S.obj (op c)).obj c ⟶ x),
      IsCowedge S β → ∃! h : e ⟶ x, ∀ c : C, ζ c ≫ h = β c

-- Lean proof: the coend construction satisfies Definition 9.6.2.
/-- The multicoequalizer construction of a coend satisfies the universal
property. -/
theorem coend_isCoend
    {C : Type u}
    [Category.{v} C]
    {D : Type w}
    [Category.{v₁} D]
    (S : Cᵒᵖ ⥤ C ⥤ D)
    [HasCoend S] :
    IsCoend S (coend S) (coend.ι S) := by
  -- The cowedge condition gives the first part of the universal property.
  refine ⟨fun {a b} f => coend.condition S f, ?_⟩
  intro x β hβ
  -- Restate `hβ` with the indices explicit, as `coend.desc` expects.
  let hβ' : ∀ ⦃i j : C⦄ (g : i ⟶ j),
      (S.map g.op).app i ≫ β i = (S.obj (op j)).map g ≫ β j :=
    fun {_ _} g => hβ g
  -- The descent map and its projection give the universal arrow.
  refine ⟨coend.desc β hβ', coend.ι_desc β hβ', ?_⟩
  intro h hh
  -- Two maps into the coend are equal if their components are equal.
  apply coend.hom_ext
  intro c
  exact (hh c).trans (coend.ι_desc β hβ' c).symm

end CategoriesBook.Ch9
