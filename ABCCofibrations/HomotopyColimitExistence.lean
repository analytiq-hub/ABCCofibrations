/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedColimitApproximation
public import ABCCofibrations.AdjunctionKan

/-! # Existence of homotopy colimits without CF6 (Lemma 9.6.2′(c), Theorem 9.6.3′)

Let `u : D₁ ⥤ D₂` be a functor of small categories and `M` a precofibration
category satisfying CF5, T3c and two out of six.

* **Lemma 9.6.2′(1)(c).** The inclusion `M^{D₁}_{colim u} ⥤ M^{D₁}` induces an
  equivalence of homotopy categories (`isLocalizedEquivalence_colimInclusion`). Both
  `colim_q` into `M^{D₁}_{colim u}` and into `M^{D₁}` are cofibrant approximations,
  and the second is the first followed by the inclusion.
* **Theorem 9.6.3′, existence (Definition 9.6.1).** The homotopy colimit
  `(𝕃colim^u, ε_u)` exists (`hasRightKanExtension_colim`): `colim^u` followed by
  `γ_{D₂}` has a Kan extension along the inclusion followed by `γ_{D₁}`.

In mathlib's terminology this is a *right* Kan extension (the 2-cell goes from
`γ_{D₁} i ⋙ 𝕃colim^u` to `γ_{D₂} colim^u`); the paper's Definition 9.6.1 calls it
a left Kan extension, following the swapped naming of its Definition 4.3.1. CF6 is
not used.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v w

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory RelativeColimit

namespace TelescopedResolution

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] (u : D₁ ⥤ D₂)
  (M : Type w) [Category.{v} M] [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M]
  [HasInitial M]

/-- The inclusion `M^{D₁}_{colim u} ⥤ M^{D₁}`, as a morphism of localizers. -/
def colimInclusion :
    LocalizerMorphism (weakEquivalences (ColimDiagram u M))
      (weakEquivalences (PointwiseDiagram D₁ M)) where
  functor := (hasLanProperty u M).ι
  map _ _ _ hf := hf

variable {M} [ABCPrecofibrationCategory M] (h5 : CoproductCofibrationAxiom.{0} M)
  (h5t : TrivialCoproductAxiom.{0} M)
  (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
  (hT : Zigzag.ConstantTelescopeAxiom M)
  [ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D₁) M)]
  [IsPrecofibrationClosed (restrictedProperty D₁ M)]
  [ABCPrecofibrationCategory (ColimDiagram u M)]
  [ABCPrecofibrationCategory (PointwiseDiagram D₁ M)]

include h5 h5t h26 hT in
/-- **Lemma 9.6.2′(1)(c).** The inclusion `M^{D₁}_{colim u} ⥤ M^{D₁}` induces an
equivalence of homotopy categories. -/
theorem isLocalizedEquivalence_colimInclusion : (colimInclusion u M).IsLocalizedEquivalence := by
  have := isCofibrantApproximation_colimU u h5 h5t h26 hT
  have := isCofibrantApproximation_colimFunctor (D := D₁) h5 h5t h26 hT
  let ΦU := IsCofibrantApproximation.toLocalizerMorphism (colimU u h5)
  let Φ := IsCofibrantApproximation.toLocalizerMorphism (colimFunctor (D := D₁) h5)
  let Ψ := colimInclusion u M
  let LS := (weakEquivalences (Source D₁ M)).Q
  let LC := (weakEquivalences (ColimDiagram u M)).Q
  let γ := (weakEquivalences (PointwiseDiagram D₁ M)).Q
  let FU := ΦU.localizedFunctor LS LC
  let F := Φ.localizedFunctor LS γ
  let G := Ψ.localizedFunctor LC γ
  let e : LS ⋙ (FU ⋙ G) ≅ LS ⋙ F :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (CatCommSq.iso ΦU.functor LS LC FU).symm G ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (colimU u h5) (CatCommSq.iso Ψ.functor LC γ G).symm ≪≫
      CatCommSq.iso Φ.functor LS γ F
  let e' : FU ⋙ G ≅ F :=
    (Localization.whiskeringLeftFunctor' LS (weakEquivalences (Source D₁ M)) _).preimageIso e
  have : (FU ⋙ G).IsEquivalence := Functor.isEquivalence_of_iso e'.symm
  have : G.IsEquivalence := Functor.isEquivalence_of_comp_left FU G
  exact LocalizerMorphism.IsLocalizedEquivalence.mk' Ψ LC γ G

include h5 h5t h26 hT in
/-- **Theorem 9.6.3′, existence of homotopy colimits (Definition 9.6.1).** Assume
CF5, T3c and two out of six. For any localizations `γ₁` of `M^{D₁}` and `γ₂` of
`M^{D₂}`, the functor `colim^u` followed by `γ₂` has a Kan extension along the
inclusion `M^{D₁}_{colim u} ⥤ M^{D₁}` followed by `γ₁`. This is the homotopy colimit
`𝕃colim^u`; mathlib calls it a right Kan extension. CF6 is not used. -/
theorem hasRightKanExtension_colim {H₁ H₂ : Type*} [Category H₁] [Category H₂]
    (γ₁ : PointwiseDiagram D₁ M ⥤ H₁)
    [γ₁.IsLocalization (weakEquivalences (PointwiseDiagram D₁ M))]
    (γ₂ : PointwiseDiagram D₂ M ⥤ H₂)
    [γ₂.IsLocalization (weakEquivalences (PointwiseDiagram D₂ M))] :
    ((hasLanProperty u M).ι ⋙ γ₁).HasRightKanExtension (colimFunctorU u ⋙ γ₂) := by
  let LC := (weakEquivalences (ColimDiagram u M)).Q
  obtain ⟨LU, ε, hLU, -⟩ := exists_totalLeftDerivedFunctor_colim u h5 h5t h26 hT LC γ₂
  have : LU.IsRightKanExtension ε := hLU.isRightKanExtension
  have hC : LC.HasRightKanExtension (colimFunctorU u ⋙ γ₂) :=
    Functor.HasRightKanExtension.mk LU ε
  have := isLocalizedEquivalence_colimInclusion u h5 h5t h26 hT
  let Ψ := colimInclusion u M
  let G := Ψ.localizedFunctor LC γ₁
  have h₁ : (LC ⋙ G).HasRightKanExtension (colimFunctorU u ⋙ γ₂) := by
    have := (hasRightKanExtension_comp_equivalence_iff (γ := LC) G.asEquivalence
      (u := colimFunctorU u ⋙ γ₂)).2 hC
    exact this
  exact (Functor.hasRightExtension_iff_of_iso₁ (CatCommSq.iso Ψ.functor LC γ₁ G).symm _).1 h₁

end TelescopedResolution

namespace TelescopedResolution

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] (u : D₁ ⥤ D₂)
  {M : Type w} [Category.{v} M] [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M]
  [HasInitial M] [ABCPrecofibrationCategory M]

/-- **Theorem 9.6.3′, existence**, with every structure supplied from the
hypotheses. Assume CF5, T3c and two out of six. Then the homotopy colimit along
any functor `u : D₁ ⥤ D₂` of small categories exists in the sense of Definition
9.6.1 (a right Kan extension in mathlib's terminology), and `M^{D₁}_{colim u}` has
the same homotopy category as `M^{D₁}`. CF6 is not used. -/
theorem exists_homotopyColimit (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M) {H₁ H₂ : Type*} [Category H₁] [Category H₂]
    (γ₁ : PointwiseDiagram D₁ M ⥤ H₁)
    [γ₁.IsLocalization (weakEquivalences (PointwiseDiagram D₁ M))]
    (γ₂ : PointwiseDiagram D₂ M ⥤ H₂)
    [γ₂.IsLocalization (weakEquivalences (PointwiseDiagram D₂ M))] :
    (colimInclusion u M).IsLocalizedEquivalence ∧
      ((hasLanProperty u M).ι ⋙ γ₁).HasRightKanExtension (colimFunctorU u ⋙ γ₂) := by
  have := ReedyDiagram.precofibrationCategory_of_coproductCofibrationAxiom
    (D := TelescopedResolution D₁) h5
  have := isPrecofibrationClosed_restricted (D := D₁) h5
  have := precofibrationCategory_colimDiagram u h5 h5t h26 hT
  have := PointwiseDiagram.precofibrationCategory_telescoped (D := D₁) h5 h5t h26 hT
  exact ⟨isLocalizedEquivalence_colimInclusion u h5 h5t h26 hT,
    hasRightKanExtension_colim u h5 h5t h26 hT γ₁ γ₂⟩

end TelescopedResolution

end ABCCofibrations
