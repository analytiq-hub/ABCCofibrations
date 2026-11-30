/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.HomotopyColimitAdjunction
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-! # The left adjoint of `ho u*` is the homotopy colimit

The functor `𝕃colim^u = derivedV₁ : ho M^{D₁} ⥤ ho M^{D₂}` of
`HomotopyColimitAdjunction.lean` is the homotopy colimit of Definition 9.6.1: with
the comparison `ε` built from the chosen resolutions, it is a left derived
functor of `colim^u : M^{D₁}_{colim u} ⥤ M^{D₂}` along the inclusion followed by
`γ_{D₁}` (`isLeftDerivedFunctor_derivedV₁`), hence a Kan extension (a right Kan
extension in mathlib's terminology). Together with the adjunction this proves
Theorem 9.6.3′ (`homotopyColimit_exists_and_adjoint`). CF6 is not used.

`ε` at `X` is `colim^u` of the resolution `colim_q (P X) ⟶ X`. It is natural by the
fraction calculus, and it is invertible on `colim_q`-images because `colim^u`
inverts weak equivalences between them (the counit of the total left derived
functor is invertible there). Mathlib's criterion for derivability structures
(`LocalizerMorphism.Derives.isLeftDerivedFunctor_of_isIso`) concludes.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v w

open CategoryTheory Limits HomotopicalAlgebra Localization.Construction

namespace ABCCofibrations

open ABCPrecofibrationCategory RelativeColimit IsCofibrantApproximation

namespace TelescopedResolution

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] (u : D₁ ⥤ D₂)
  {M : Type w} [Category.{v} M] [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M]
  [HasInitial M] [ABCPrecofibrationCategory M] (h5 : CoproductCofibrationAxiom.{0} M)
  (h5t : TrivialCoproductAxiom.{0} M)
  (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
  (hT : Zigzag.ConstantTelescopeAxiom M)
  [ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D₁) M)]
  [IsPrecofibrationClosed (restrictedProperty D₁ M)]
  [ABCPrecofibrationCategory (PointwiseDiagram D₁ M)]
  [ABCPrecofibrationCategory (ColimDiagram u M)]

omit [ABCPrecofibrationCategory (PointwiseDiagram D₁ M)] in
include h5t h26 hT in
/-- `colim^u` inverts weak equivalences between `colim_q`-images, in `ho M^{D₂}`. -/
theorem isIso_Q_map_colimFunctorU_map {A A' : Source D₁ M}
    (w : (colimU u h5).obj A ⟶ (colimU u h5).obj A') [WeakEquivalence w] :
    IsIso ((weakEquivalences (PointwiseDiagram D₂ M)).Q.map ((colimFunctorU u).map w)) := by
  obtain ⟨LU, ε, -, hiso⟩ := exists_totalLeftDerivedFunctor_colim u h5 h5t h26 hT
    (weakEquivalences (ColimDiagram u M)).Q (weakEquivalences (PointwiseDiagram D₂ M)).Q
  have := hiso A
  have := hiso A'
  have := MorphismProperty.Q_inverts _ _ (inferInstance : WeakEquivalence w).mem
  have : IsIso (((weakEquivalences (ColimDiagram u M)).Q ⋙ LU).map w) :=
    Functor.map_isIso LU ((weakEquivalences (ColimDiagram u M)).Q.map w)
  have e : (colimFunctorU u ⋙ (weakEquivalences (PointwiseDiagram D₂ M)).Q).map w =
      inv (ε.app ((colimU u h5).obj A)) ≫
        ((weakEquivalences (ColimDiagram u M)).Q ⋙ LU).map w ≫ ε.app ((colimU u h5).obj A') := by
    rw [ε.naturality, IsIso.inv_hom_id_assoc]
  change IsIso ((colimFunctorU u ⋙ (weakEquivalences (PointwiseDiagram D₂ M)).Q).map w)
  rw [e]
  infer_instance

variable [IsCofibrantApproximation (colimFunctor (D := D₁) (M := M) h5)]
  (P : PointwiseDiagram D₁ M → Source D₁ M)
  (p : ∀ X, (colimFunctor h5).obj (P X) ⟶ X) [∀ X, WeakEquivalence (p X)]

/-- The resolution `colim_q (P X) ⟶ X`, in `M^{D₁}_{colim u}`. -/
noncomputable def resolutionHom (X : ColimDiagram u M) : (colimU u h5).obj (P X.obj) ⟶ X :=
  ObjectProperty.homMk (p X.obj)

/-- The homotopy colimit functor `𝕃colim^u`. -/
noncomputable abbrev hocolim :
    (weakEquivalences (PointwiseDiagram D₁ M)).Localization ⥤
      (weakEquivalences (PointwiseDiagram D₂ M)).Localization :=
  derivedV₁ (colimFunctor h5) (colimUq u h5) (weakEquivalence_colimUq_map u h5 h5t) P p

/-- The comparison `ε : 𝕃colim^u ∘ γ_{D₁} ∘ i ⟶ γ_{D₂} ∘ colim^u`. -/
noncomputable def hocolimCounit :
    ((hasLanProperty u M).ι ⋙ (weakEquivalences (PointwiseDiagram D₁ M)).Q) ⋙
        hocolim u h5 h5t P p ⟶
      colimFunctorU u ⋙ (weakEquivalences (PointwiseDiagram D₂ M)).Q where
  app X := ((weakEquivalences (PointwiseDiagram D₂ M)).Q.map
    ((colimFunctorU u).map (resolutionHom u h5 P p X)) :
      (weakEquivalences (PointwiseDiagram D₂ M)).Q.obj ((colimUq u h5).obj (P X.obj)) ⟶ _)
  naturality X Y f := by
    let φ := Classical.choice (ResolutionFraction.nonempty (colimFunctor h5) (p X.obj) (p Y.obj)
      f.hom)
    let c : (colimU u h5).obj φ.fraction.Y' ⟶ Y := ObjectProperty.homMk φ.comparison
    have hs : (colimU u h5).map φ.fraction.s ≫ c = resolutionHom u h5 P p Y :=
      ObjectProperty.hom_ext _ φ.denominator
    have hf : (colimU u h5).map φ.fraction.f ≫ c = resolutionHom u h5 P p X ≫ f :=
      ObjectProperty.hom_ext _ φ.numerator
    have hm := φ.fraction.map_comp_map_s (colimUq u h5 ⋙ (weakEquivalences _).Q)
      (inverts_v₁ (colimUq u h5) (weakEquivalence_colimUq_map u h5 h5t))
    change (hocolim u h5 h5t P p).map ((weakEquivalences _).Q.map f.hom) ≫ _ = _
    rw [derivedV₁_map_Q (colimFunctor h5) (colimUq u h5) (weakEquivalence_colimUq_map u h5 h5t) P p]
    change φ.fraction.map (colimUq u h5 ⋙ (weakEquivalences _).Q)
      (inverts_v₁ (colimUq u h5) (weakEquivalence_colimUq_map u h5 h5t)) ≫ _ = _
    change _ ≫ (weakEquivalences (PointwiseDiagram D₂ M)).Q.map
      ((colimFunctorU u).map (resolutionHom u h5 P p Y)) = _
    rw [← hs, Functor.map_comp, Functor.map_comp, ← Category.assoc]
    erw [hm]
    change (weakEquivalences _).Q.map ((colimFunctorU u).map ((colimU u h5).map φ.fraction.f)) ≫
      _ = _
    rw [← Functor.map_comp, ← Functor.map_comp, hf, Functor.map_comp, Functor.map_comp]
    rfl

include h26 hT in
theorem isIso_hocolimCounit_app (A : Source D₁ M) :
    IsIso ((hocolimCounit u h5 h5t P p).app ((colimU u h5).obj A)) := by
  have : WeakEquivalence (resolutionHom u h5 P p ((colimU u h5).obj A)) :=
    (RelativeColimit.weakEquivalence_iff _).2 (inferInstance : WeakEquivalence (p _)).mem
  exact isIso_Q_map_colimFunctorU_map u h5 h5t h26 hT _

include h26 hT in
/-- **`𝕃colim^u` is the homotopy colimit (Definition 9.6.1).** It is a Kan extension of
`γ_{D₂} ∘ colim^u` along `γ_{D₁} ∘ i`, where `i : M^{D₁}_{colim u} ⥤ M^{D₁}` is the
inclusion; in mathlib's terminology a right Kan extension, obtained as a left derived
functor. -/
theorem isRightKanExtension_hocolim :
    (hocolim u h5 h5t P p).IsRightKanExtension (hocolimCounit u h5 h5t P p) := by
  have := isCofibrantApproximation_colimU u h5 h5t h26 hT
  have := isLocalizedEquivalence_colimInclusion u h5 h5t h26 hT
  have : ((colimInclusion u M).functor ⋙
      (weakEquivalences (PointwiseDiagram D₁ M)).Q).IsLocalization
      (weakEquivalences (ColimDiagram u M)) := inferInstance
  have : ((hasLanProperty u M).ι ⋙ (weakEquivalences (PointwiseDiagram D₁ M)).Q).IsLocalization
      (weakEquivalences (ColimDiagram u M)) := this
  have hD : (toLocalizerMorphism (colimU u h5)).Derives
      (colimFunctorU u ⋙ (weakEquivalences (PointwiseDiagram D₂ M)).Q) :=
    fun _ _ f hf ↦ MorphismProperty.Q_inverts _ _
      (weakEquivalence_colimUq_map u h5 h5t f ⟨hf⟩).mem
  have := hD.isLeftDerivedFunctor_of_isIso (hocolimCounit u h5 h5t P p)
    (isIso_hocolimCounit_app u h5 h5t h26 hT P p)
  exact Functor.IsLeftDerivedFunctor.isRightKanExtension _ _ (weakEquivalences (ColimDiagram u M))

end TelescopedResolution

namespace TelescopedResolution

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] (u : D₁ ⥤ D₂)
  {M : Type w} [Category.{v} M] [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M]
  [HasInitial M] [ABCPrecofibrationCategory M]

/-- **Theorem 9.6.3′ (existence of homotopy colimits and the adjunction).** Let `M`
satisfy CF1–CF4 and CF5, and assume T3c and two out of six. For any functor
`u : D₁ ⥤ D₂` of small categories, the homotopy colimit `(𝕃colim^u, ε_u)` of
Definition 9.6.1 exists (a right Kan extension of `γ_{D₂} ∘ colim^u` along
`γ_{D₁} ∘ i` in mathlib's terminology), and `𝕃colim^u ⊣ ho u*`. CF6 is not used. -/
theorem homotopyColimit_exists_and_adjoint (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M) :
    ∃ (L : (weakEquivalences (PointwiseDiagram D₁ M)).Localization ⥤
        (weakEquivalences (PointwiseDiagram D₂ M)).Localization)
      (ε : ((hasLanProperty u M).ι ⋙ (weakEquivalences (PointwiseDiagram D₁ M)).Q) ⋙ L ⟶
        colimFunctorU u ⋙ (weakEquivalences (PointwiseDiagram D₂ M)).Q),
      L.IsRightKanExtension ε ∧
        Nonempty (L ⊣ derivedV₂ (restriction u M) (weakEquivalence_restriction_map u)) := by
  have := ReedyDiagram.precofibrationCategory_of_coproductCofibrationAxiom
    (D := TelescopedResolution D₁) h5
  have := isPrecofibrationClosed_restricted (D := D₁) h5
  have := precofibrationCategory_colimDiagram u h5 h5t h26 hT
  have := PointwiseDiagram.precofibrationCategory_telescoped (D := D₁) h5 h5t h26 hT
  have := isCofibrantApproximation_colimFunctor (D := D₁) h5 h5t h26 hT
  obtain ⟨P, p, hp⟩ := exists_resolutions (D₁ := D₁) h5 h5t h26 hT
  exact ⟨hocolim u h5 h5t P p, hocolimCounit u h5 h5t P p,
    isRightKanExtension_hocolim u h5 h5t h26 hT P p,
    ⟨partialAdjunction (colimFunctor h5) (colimUq u h5) (restriction u M)
      (weakEquivalence_colimUq_map u h5 h5t) (weakEquivalence_restriction_map u)
      (ζColim u h5) (ζColim_comp_left u h5) (ζColim_comp_right u h5) P p⟩⟩

end TelescopedResolution

end ABCCofibrations
