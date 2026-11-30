/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.HomotopyColimitExistence
public import ABCCofibrations.PartialAdjunction

/-! # The homotopy colimit is left adjoint to `ho u*` (Theorem 9.6.3′, adjunction)

Let `u : D₁ ⥤ D₂` and assume CF5, T3c and two out of six. Apply the abstract
partial adjunction (Theorem 5.8.3 with `t₂ = 1`, `PartialAdjunction.lean`) to

* `t₁ = colim_q : Source ⥤ M^{D₁}`, a cofibrant approximation (Prop. 9.5.7′);
* `v₁ = colim^u ∘ colim_q : Source ⥤ M^{D₂}`, which preserves weak equivalences;
* `v₂ = u* : M^{D₂} ⥤ M^{D₁}`;
* `ζ : (colim^u colim_q X ⟶ B) ≃ (colim_q X ⟶ u* B)`, the universal property of the
  left Kan extension along `u`.

This gives a functor `𝕃colim^u : ho M^{D₁} ⥤ ho M^{D₂}` with `𝕃colim^u ⊣ ho u*`
(`homotopyColimitAdjunction`), which extends `colim^u colim_q`
(`homotopyColimitRestrictionIso`). CF6 is not used. The homotopy categories are
the constructed localizations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v w

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory RelativeColimit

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

/-- `v₁ = colim^u ∘ colim_q`. -/
noncomputable abbrev colimUq : Source D₁ M ⥤ PointwiseDiagram D₂ M :=
  colimU u h5 ⋙ colimFunctorU u

variable (M) in
/-- `v₂ = u*`, on pointwise diagrams. -/
abbrev restriction : PointwiseDiagram D₂ M ⥤ PointwiseDiagram D₁ M :=
  (Functor.whiskeringLeft D₁ D₂ M).obj u

omit [ABCPrecofibrationCategory (PointwiseDiagram D₁ M)] in
include h5t in
theorem weakEquivalence_colimUq_map {A B : Source D₁ M} (f : A ⟶ B) (hf : WeakEquivalence f) :
    WeakEquivalence ((colimUq u h5).map f) := by
  have := hasLan h5 A
  have := hasLanQu u h5 A
  have := hasLan h5 B
  have := hasLanQu u h5 B
  obtain ⟨_, hAR⟩ := isReedyCofibrant_und A
  obtain ⟨_, hBR⟩ := isReedyCofibrant_und B
  exact ⟨fun d ↦ weakEquivalence_lanMap_lanObjMap u h5 h5t hAR hBR f.hom.hom
    ((weakEquivalence_source_iff f).1 hf) d⟩

omit [CategoryWithCofibrations M] [HasInitial M] [ABCPrecofibrationCategory M] in
theorem weakEquivalence_restriction_map {B B' : PointwiseDiagram D₂ M} (f : B ⟶ B')
    (hf : WeakEquivalence f) : WeakEquivalence ((restriction u M).map f) :=
  ⟨fun d ↦ hf.mem (u.obj d)⟩

/-- The partial adjunction `ζ`, from the universal property of `colim^u`. -/
noncomputable def ζColim (A : Source D₁ M) (B : PointwiseDiagram D₂ M) :
    ((colimUq u h5).obj A ⟶ B) ≃ ((colimFunctor h5).obj A ⟶ (restriction u M).obj B) :=
  (lan ((colimU u h5).obj A)).homEquivOfIsLeftKanExtension (unit ((colimU u h5).obj A))
    (B : D₂ ⥤ M)

omit [ABCPrecofibrationCategory (PointwiseDiagram D₁ M)] in
theorem ζColim_comp_left {A A' : Source D₁ M} {B : PointwiseDiagram D₂ M} (a : A ⟶ A')
    (g : (colimUq u h5).obj A' ⟶ B) :
    ζColim u h5 A B ((colimUq u h5).map a ≫ g) =
      (colimFunctor h5).map a ≫ ζColim u h5 A' B g := by
  apply NatTrans.ext
  funext d
  change (unit ((colimU u h5).obj A)).app d ≫ (lanMap ((colimU u h5).map a)).app (u.obj d) ≫
      g.app (u.obj d) = ((colimU u h5).map a).hom.app d ≫ (unit ((colimU u h5).obj A')).app d ≫
      g.app (u.obj d)
  rw [lanMap_unit_assoc]

omit [ABCPrecofibrationCategory (PointwiseDiagram D₁ M)] in
theorem ζColim_comp_right {A : Source D₁ M} {B B' : PointwiseDiagram D₂ M}
    (g : (colimUq u h5).obj A ⟶ B) (b : B ⟶ B') :
    ζColim u h5 A B' (g ≫ b) = ζColim u h5 A B g ≫ (restriction u M).map b := by
  apply NatTrans.ext
  funext d
  change (unit ((colimU u h5).obj A)).app d ≫ g.app (u.obj d) ≫ b.app (u.obj d) =
    ((unit ((colimU u h5).obj A)).app d ≫ g.app (u.obj d)) ≫ b.app (u.obj d)
  rw [Category.assoc]

include h5t h26 hT in
/-- Resolutions along `colim_q` exist. -/
theorem exists_resolutions :
    ∃ (P : PointwiseDiagram D₁ M → Source D₁ M)
      (p : ∀ X, (colimFunctor h5).obj (P X) ⟶ X), ∀ X, WeakEquivalence (p X) := by
  have := isCofibrantApproximation_colimFunctor (D := D₁) h5 h5t h26 hT
  let R (X : PointwiseDiagram D₁ M) :
      (IsCofibrantApproximation.toLocalizerMorphism (colimFunctor (D := D₁) h5)).LeftResolution X :=
    Classical.choice (IsCofibrantApproximation.hasLeftResolutions (colimFunctor h5) X)
  exact ⟨fun X ↦ (R X).X₁, fun X ↦ (R X).w, fun X ↦ ⟨(R X).hw⟩⟩

include h5t h26 hT in
/-- **Theorem 9.6.3′, adjunction.** Assume CF5, T3c and two out of six. There is a
functor `𝕃colim^u : ho M^{D₁} ⥤ ho M^{D₂}`, extending `colim^u colim_q` on cofibrant
restricted Reedy `Ẽ₁`-diagrams, which is left adjoint to `ho u*`. CF6 is not used. -/
theorem exists_homotopyColimit_adjunction :
    ∃ (L : (weakEquivalences (PointwiseDiagram D₁ M)).Localization ⥤
        (weakEquivalences (PointwiseDiagram D₂ M)).Localization),
      Nonempty (L ⊣ IsCofibrantApproximation.derivedV₂ (restriction u M)
        (weakEquivalence_restriction_map u)) ∧
      Nonempty (colimFunctor h5 ⋙ (weakEquivalences (PointwiseDiagram D₁ M)).Q ⋙ L ≅
        colimUq u h5 ⋙ (weakEquivalences (PointwiseDiagram D₂ M)).Q) := by
  have := isCofibrantApproximation_colimFunctor (D := D₁) h5 h5t h26 hT
  obtain ⟨P, p, hp⟩ := exists_resolutions (D₁ := D₁) h5 h5t h26 hT
  exact ⟨_, ⟨IsCofibrantApproximation.partialAdjunction (colimFunctor h5) (colimUq u h5)
    (restriction u M) (weakEquivalence_colimUq_map u h5 h5t) (weakEquivalence_restriction_map u)
    (ζColim u h5) (ζColim_comp_left u h5) (ζColim_comp_right u h5) P p⟩,
    ⟨IsCofibrantApproximation.derivedV₁RestrictionIso _ _ _ P p⟩⟩

end TelescopedResolution

end ABCCofibrations
