/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ConservationDirect
public import ABCCofibrations.HomotopyColimitsCF5

/-! # Homotopy colimits of direct diagrams in `(C, W)`

Let `C` satisfy CF1–CF5 and let `D` be a small direct category. By conservation
(`isIso_map_of_isIso_app_of_isDirect`), the localization of `D`-diagrams at the
pointwise weak equivalences inverts the pointwise saturated weak equivalences, so it
is also a localization at them (`isLocalization_pointwise_saturated`). The homotopy
category of `D`-diagrams is therefore the same for `W` and for its saturation.

Transporting `homotopyColimit_exists_and_adjoint_of_CF5` across these equivalences
gives Theorem 9.6.3′ for `(C, W)` itself, along any functor `u : D₁ ⥤ D₂` of small
direct categories (`homotopyColimit_exists_and_adjoint_of_isDirect`). Two out of six
and CF6 are not used.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
universe v u
open CategoryTheory Limits HomotopicalAlgebra Localization.Construction
namespace ABCCofibrations
open ABCPrecofibrationCategory RelativeColimit TelescopedResolution

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C] [HasInitial C] [ABCPrecofibrationCategory C]

/-- For a small direct `D`, the localization of `D`-diagrams at the pointwise weak
equivalences is also a localization at the pointwise saturated weak equivalences. -/
theorem isLocalization_pointwise_saturated (D : Type) [SmallCategory D] [IsDirect D]
    (h5 : CoproductCofibrationAxiom.{0} C) (h5t : TrivialCoproductAxiom.{0} C) :
    ((weakEquivalences (PointwiseDiagram D C)).Q :
      PointwiseDiagram D (Saturated C) ⥤ _).IsLocalization
      (weakEquivalences (PointwiseDiagram D (Saturated C))) := by
  let W : MorphismProperty (PointwiseDiagram D (Saturated C)) :=
    weakEquivalences (PointwiseDiagram D C)
  let Q : PointwiseDiagram D (Saturated C) ⥤ _ := (weakEquivalences (PointwiseDiagram D C)).Q
  have : Q.IsLocalization W := inferInstanceAs
    ((weakEquivalences (PointwiseDiagram D C)).Q.IsLocalization
      (weakEquivalences (PointwiseDiagram D C)))
  have : (𝟭 (weakEquivalences (PointwiseDiagram D C)).Localization).IsLocalization ⊥ :=
    Functor.IsLocalization.for_id _ bot_le
  have h := Functor.IsLocalization.comp Q (𝟭 _) W ⊥
    (weakEquivalences (PointwiseDiagram D (Saturated C)))
    (fun _ _ f hf ↦ isIso_map_of_isIso_app_of_isDirect h5 h5t (M := C) f
      (fun d ↦ (hf d).mem))
    (fun _ _ f hf d ↦ ⟨Localization.inverts (weakEquivalences C).Q _ _ (hf d).mem⟩)
    bot_le
  exact h

/-- **Theorem 9.6.3′ for `(C, W)` and direct diagrams.** Let `C` satisfy CF1–CF5 and
let `u : D₁ ⥤ D₂` be a functor of small direct categories. Homotopy colimits along `u`
exist in the sense of Definition 9.6.1 (a right Kan extension in mathlib's
terminology) and are left adjoint to `ho u*`, for the pointwise weak equivalences of
`C` itself. Two out of six, saturation of `W` and CF6 are not used. -/
theorem homotopyColimit_exists_and_adjoint_of_isDirect {D₁ D₂ : Type} [SmallCategory D₁]
    [SmallCategory D₂] [IsDirect D₁] [IsDirect D₂] (u : D₁ ⥤ D₂)
    (h5 : CoproductCofibrationAxiom.{0} C) (h5t : TrivialCoproductAxiom.{0} C) :
    ∃ (L : (weakEquivalences (PointwiseDiagram D₁ C)).Localization ⥤
        (weakEquivalences (PointwiseDiagram D₂ C)).Localization)
      (ε : ((hasLanProperty u C).ι ⋙ (weakEquivalences (PointwiseDiagram D₁ C)).Q) ⋙ L ⟶
        colimFunctorU u ⋙ (weakEquivalences (PointwiseDiagram D₂ C)).Q),
      L.IsRightKanExtension ε ∧
        Nonempty (L ⊣ IsCofibrantApproximation.derivedV₂ (restriction u C)
          (weakEquivalence_restriction_map u)) := by
  let S := Saturated C
  let := saturated_precofibrationCategory (C := C)
  obtain ⟨Ls, εs, hK, ⟨adj⟩⟩ := homotopyColimit_exists_and_adjoint_of_CF5 (C := C) u h5 h5t
  let Ws₁ := weakEquivalences (PointwiseDiagram D₁ S)
  let Ws₂ := weakEquivalences (PointwiseDiagram D₂ S)
  let Q₁ : PointwiseDiagram D₁ S ⥤ _ := (weakEquivalences (PointwiseDiagram D₁ C)).Q
  let Q₂ : PointwiseDiagram D₂ S ⥤ _ := (weakEquivalences (PointwiseDiagram D₂ C)).Q
  have : Q₁.IsLocalization Ws₁ := isLocalization_pointwise_saturated (C := C) D₁ h5 h5t
  have : Q₂.IsLocalization Ws₂ := isLocalization_pointwise_saturated (C := C) D₂ h5 h5t
  let E₁ := Localization.uniq Ws₁.Q Q₁ Ws₁
  let E₂ := Localization.uniq Ws₂.Q Q₂ Ws₂
  let e₁ : Ws₁.Q ⋙ E₁.functor ≅ Q₁ := Localization.compUniqFunctor _ _ _
  let e₂ : Ws₂.Q ⋙ E₂.functor ≅ Q₂ := Localization.compUniqFunctor _ _ _
  let e₁' : Q₁ ⋙ E₁.inverse ≅ Ws₁.Q :=
    Functor.isoWhiskerRight e₁.symm E₁.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E₁.unitIso.symm ≪≫ Functor.rightUnitor _
  let e₂' : Q₂ ⋙ E₂.inverse ≅ Ws₂.Q :=
    Functor.isoWhiskerRight e₂.symm E₂.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E₂.unitIso.symm ≪≫ Functor.rightUnitor _
  let L := E₁.inverse ⋙ Ls ⋙ E₂.functor
  -- The Kan extension property.
  have hK₂ := (Functor.isRightKanExtension_postcompose₂_iff Ls εs E₂.functor).2 hK
  let ι := (hasLanProperty u S).ι
  let iso : 𝟭 _ ⋙ ι ⋙ Ws₁.Q ≅ (ι ⋙ Q₁) ⋙ E₁.inverse :=
    Functor.leftUnitor _ ≪≫
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ι e₁').symm
  let e : colimFunctorU u ⋙ Q₂ ≅ 𝟭 _ ⋙ (colimFunctorU u ⋙ Ws₂.Q) ⋙ E₂.functor :=
    Functor.isoWhiskerLeft (colimFunctorU u) e₂.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      (Functor.leftUnitor _).symm
  let α₂ := (Functor.associator _ _ _).inv ≫ Functor.whiskerRight εs E₂.functor
  let ε : (ι ⋙ Q₁) ⋙ L ⟶ colimFunctorU u ⋙ Q₂ :=
    Functor.whiskerLeft (ι ⋙ Q₁) (Iso.refl L).inv ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight iso.inv (Ls ⋙ E₂.functor) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (𝟭 _) α₂ ≫ e.inv
  have hε : L.IsRightKanExtension ε :=
    (Functor.isRightKanExtension_iff_precomp_equivalence ε α₂ (G := 𝟭 _) (G' := E₁.inverse)
      iso e (Iso.refl _) rfl).1 hK₂
  -- The adjunction.
  let Rs := IsCofibrantApproximation.derivedV₂ (restriction u S)
    (weakEquivalence_restriction_map u)
  let F := restriction u S ⋙ Q₁
  have : Localization.Lifting Q₂ Ws₂ F ((E₂.inverse ⋙ Rs) ⋙ E₁.functor) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e₂' Rs ≪≫ eqToIso (fac _ _)) E₁.functor ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₁⟩
  have : Localization.Lifting Q₂ Ws₂ F (IsCofibrantApproximation.derivedV₂ (restriction u C)
      (weakEquivalence_restriction_map u)) :=
    ⟨eqToIso (fac _ _)⟩
  let isoR := Localization.liftNatIso Q₂ Ws₂ F F ((E₂.inverse ⋙ Rs) ⋙ E₁.functor)
    (IsCofibrantApproximation.derivedV₂ (restriction u C) (weakEquivalence_restriction_map u))
    (Iso.refl F)
  exact ⟨L, ε, hε,
    ⟨(E₁.symm.toAdjunction.comp (adj.comp E₂.toAdjunction)).ofNatIsoRight isoR⟩⟩

end ABCCofibrations
