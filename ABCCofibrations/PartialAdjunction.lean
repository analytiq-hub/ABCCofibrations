/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.CofibrantApproximationLocalization

/-! # Abstract Quillen partial adjunction (Theorem 5.8.3, case `t₂ = 1`)

Let `F : C ⥤ D` be a cofibrant approximation, `N` a category with weak equivalences,
and `v₁ : C ⥤ N`, `v₂ : N ⥤ D` functors preserving weak equivalences, with a
partial adjunction

  `ζ : (v₁ A ⟶ B) ≃ (F A ⟶ v₂ B)`,

natural in `A : C` and `B : N`. Choose resolutions `p X : F (P X) ⟶ X` of the
objects of `D`. The functor `resolutionFunctor F P p (v₁ ⋙ γ_N) : D ⥤ ho N` lifts to
`derivedV₁ : ho D ⥤ ho N`, and `v₂` induces `derivedV₂ : ho N ⥤ ho D`. Then
`derivedV₁ ⊣ derivedV₂` (`partialAdjunction`). Moreover `derivedV₁` restricted along
`F` is `v₁` (`derivedV₁RestrictionIso`).

This is the case `t₂ = 1` of Theorem 5.8.3. The paper's left cleavage along `t₁`
is replaced by resolution fractions (`ResolutionFraction`). The unit at `X` is
`ζ 1 ∘ (p X)⁻¹`, the counit at `B` is `ζ⁻¹ (p (v₂ B))`. We use the constructed
localizations `W.Localization`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u v' u' v'' u''

open CategoryTheory Limits HomotopicalAlgebra Localization.Construction

namespace ABCCofibrations

/-- A lift from the constructed localization sends `W.Q.map f` to `G.map f`. -/
theorem lift_map_Q {C E : Type*} [Category C] [Category E] {W : MorphismProperty C}
    (G : C ⥤ E) (hG : W.IsInvertedBy G) {X Y : C} (f : X ⟶ Y) :
    (lift G hG).map (W.Q.map f) = G.map f := by
  simpa using Functor.congr_hom (fac G hG) f

namespace IsCofibrantApproximation

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C] [HasInitial C] [ABCPrecofibrationCategory C]
  {D : Type u'} [Category.{v'} D] [CategoryWithCofibrations D]
  [CategoryWithWeakEquivalences D] [HasInitial D] [ABCPrecofibrationCategory D]
  (F : C ⥤ D) [IsCofibrantApproximation F]
  {N : Type u''} [Category.{v''} N] [CategoryWithWeakEquivalences N]
  (v₁ : C ⥤ N) (v₂ : N ⥤ D)
  (hv₁ : ∀ {A B : C} (f : A ⟶ B), WeakEquivalence f → WeakEquivalence (v₁.map f))
  (hv₂ : ∀ {A B : N} (f : A ⟶ B), WeakEquivalence f → WeakEquivalence (v₂.map f))
  (ζ : ∀ A B, (v₁.obj A ⟶ B) ≃ (F.obj A ⟶ v₂.obj B))
  (hζ₁ : ∀ {A A' : C} {B : N} (a : A ⟶ A') (g : v₁.obj A' ⟶ B),
    ζ A B (v₁.map a ≫ g) = F.map a ≫ ζ A' B g)
  (hζ₂ : ∀ {A : C} {B B' : N} (g : v₁.obj A ⟶ B) (b : B ⟶ B'),
    ζ A B' (g ≫ b) = ζ A B g ≫ v₂.map b)
  (P : D → C) (p : ∀ X, F.obj (P X) ⟶ X) [∀ X, WeakEquivalence (p X)]

section Partial

omit [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C] [HasInitial C]
  [ABCPrecofibrationCategory C] [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
  [HasInitial D] [ABCPrecofibrationCategory D] [IsCofibrantApproximation F]
  [CategoryWithWeakEquivalences N] in
include hζ₁ in
theorem ζ_symm_comp_left {A A' : C} {B : N} (a : A ⟶ A') (h : F.obj A' ⟶ v₂.obj B) :
    (ζ A B).symm (F.map a ≫ h) = v₁.map a ≫ (ζ A' B).symm h := by
  apply (ζ A B).injective
  rw [Equiv.apply_symm_apply, hζ₁, Equiv.apply_symm_apply]

omit [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C] [HasInitial C]
  [ABCPrecofibrationCategory C] [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
  [HasInitial D] [ABCPrecofibrationCategory D] [IsCofibrantApproximation F]
  [CategoryWithWeakEquivalences N] in
include hζ₂ in
theorem ζ_symm_comp_right {A : C} {B B' : N} (h : F.obj A ⟶ v₂.obj B) (b : B ⟶ B') :
    (ζ A B').symm (h ≫ v₂.map b) = (ζ A B).symm h ≫ b := by
  apply (ζ A B').injective
  rw [Equiv.apply_symm_apply, hζ₂, Equiv.apply_symm_apply]

/-- The unit of the partial adjunction, `ζ 1 : F A ⟶ v₂ v₁ A`. -/
def θ (A : C) : F.obj A ⟶ v₂.obj (v₁.obj A) := ζ A (v₁.obj A) (𝟙 _)

omit [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C] [HasInitial C]
  [ABCPrecofibrationCategory C] [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
  [HasInitial D] [ABCPrecofibrationCategory D] [IsCofibrantApproximation F]
  [CategoryWithWeakEquivalences N] in
include hζ₁ hζ₂ in
theorem θ_naturality {A A' : C} (a : A ⟶ A') :
    F.map a ≫ θ F v₁ v₂ ζ A' = θ F v₁ v₂ ζ A ≫ v₂.map (v₁.map a) := by
  simp only [θ]
  rw [← hζ₁, ← hζ₂, Category.comp_id, Category.id_comp]

end Partial

omit [CategoryWithCofibrations C] [HasInitial C] [ABCPrecofibrationCategory C] in
include hv₁ in
theorem inverts_v₁ : (weakEquivalences C).IsInvertedBy (v₁ ⋙ (weakEquivalences N).Q) :=
  fun _ _ f hf ↦ MorphismProperty.Q_inverts _ _ (hv₁ f ⟨hf⟩).mem

omit [CategoryWithCofibrations D] [HasInitial D] [ABCPrecofibrationCategory D] in
include hv₂ in
theorem inverts_v₂ : (weakEquivalences N).IsInvertedBy (v₂ ⋙ (weakEquivalences D).Q) :=
  fun _ _ f hf ↦ MorphismProperty.Q_inverts _ _ (hv₂ f ⟨hf⟩).mem

/-- The resolution functor `D ⥤ ho N` of `v₁`. -/
noncomputable abbrev resR : D ⥤ (weakEquivalences N).Localization :=
  resolutionFunctor F P p (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁)

/-- The induced functor `ho D ⥤ ho N`; it extends `v₁` along `F`. -/
noncomputable def derivedV₁ :
    (weakEquivalences D).Localization ⥤ (weakEquivalences N).Localization :=
  lift (resR F v₁ hv₁ P p) (resolutionFunctor_inverts F P p _ _)

/-- The functor `ho N ⥤ ho D` induced by `v₂`. -/
noncomputable def derivedV₂ :
    (weakEquivalences N).Localization ⥤ (weakEquivalences D).Localization :=
  lift (v₂ ⋙ (weakEquivalences D).Q) (inverts_v₂ v₂ hv₂)

/-- `derivedV₁` restricted along `F` is `v₁`. -/
noncomputable def derivedV₁RestrictionIso :
    F ⋙ (weakEquivalences D).Q ⋙ derivedV₁ F v₁ hv₁ P p ≅ v₁ ⋙ (weakEquivalences N).Q :=
  Functor.isoWhiskerLeft F (eqToIso (fac _ _)) ≪≫
    resolutionFunctorRestrictionIso F P p (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁)

include hζ₁ in
/-- The key computation: `R h` followed by the counit. -/
theorem resR_map_counit {X : D} {B : N} (h : X ⟶ v₂.obj B) :
    (resR F v₁ hv₁ P p).map h ≫ (weakEquivalences N).Q.map ((ζ _ _).symm (p (v₂.obj B))) =
      (weakEquivalences N).Q.map ((ζ _ _).symm (p X ≫ h)) := by
  let φ := Classical.choice (ResolutionFraction.nonempty F (p X) (p (v₂.obj B)) h)
  change φ.map (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁) ≫ _ = _
  have e₁ : (ζ _ _).symm (p (v₂.obj B)) =
      v₁.map φ.fraction.s ≫ (ζ _ _).symm φ.comparison := by
    rw [← ζ_symm_comp_left F v₁ v₂ ζ hζ₁, φ.denominator]
  have e₂ : (ζ _ _).symm (p X ≫ h) = v₁.map φ.fraction.f ≫ (ζ _ _).symm φ.comparison := by
    rw [← ζ_symm_comp_left F v₁ v₂ ζ hζ₁, φ.numerator]
  rw [e₁, e₂, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  congr 1
  exact φ.fraction.map_comp_map_s _ _

omit [∀ (X : D), WeakEquivalence (p X)] [HasInitial C] [ABCPrecofibrationCategory C]
  [CategoryWithCofibrations D] [HasInitial D] [ABCPrecofibrationCategory D]
  [IsCofibrantApproximation F] in
include hζ₁ in
/-- A restriction fraction followed by `ζ⁻¹ h`. -/
theorem restriction_map_counit {A : C} {B : N}
    (β : ResolutionFraction F (p (F.obj A)) (𝟙 (F.obj A)) (𝟙 (F.obj A)))
    (h : F.obj A ⟶ v₂.obj B) :
    β.map (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁) ≫
      (weakEquivalences N).Q.map ((ζ _ _).symm h) =
      (weakEquivalences N).Q.map ((ζ _ _).symm (p (F.obj A) ≫ h)) := by
  have e₁ : (ζ _ _).symm h = v₁.map β.fraction.s ≫ (ζ _ _).symm (β.comparison ≫ h) := by
    rw [← ζ_symm_comp_left F v₁ v₂ ζ hζ₁, ← Category.assoc, β.denominator, Category.id_comp]
  have e₂ : (ζ _ _).symm (p (F.obj A) ≫ h) =
      v₁.map β.fraction.f ≫ (ζ _ _).symm (β.comparison ≫ h) := by
    rw [← ζ_symm_comp_left F v₁ v₂ ζ hζ₁, ← Category.assoc, β.numerator, Category.comp_id]
  rw [e₁, e₂, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  congr 1
  exact β.fraction.map_comp_map_s _ _

/-- A restriction fraction computes `R (p X)`. -/
theorem restriction_map_eq (X : D)
    (β : ResolutionFraction F (p (F.obj (P X))) (𝟙 (F.obj (P X))) (𝟙 (F.obj (P X)))) :
    β.map (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁) = (resR F v₁ hv₁ P p).map (p X) := by
  let φ := Classical.choice
    (ResolutionFraction.nonempty F (p (F.obj (P X))) (p X) (p X))
  change _ = φ.map (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁)
  exact fraction_map_eq_of_ambient_comparison F β.fraction φ.fraction
    (β.comparison ≫ p X) φ.comparison
    (by rw [← Category.assoc, β.numerator, φ.numerator, Category.comp_id])
    (by rw [← Category.assoc, β.denominator, φ.denominator, Category.id_comp]) _ _

instance isIso_Q_map_p (X : D) : IsIso ((weakEquivalences D).Q.map (p X)) :=
  MorphismProperty.Q_inverts _ _ (inferInstance : WeakEquivalence (p X)).mem

theorem derivedV₁_map_Q {X Y : D} (f : X ⟶ Y) :
    (derivedV₁ F v₁ hv₁ P p).map ((weakEquivalences D).Q.map f) =
      (resR F v₁ hv₁ P p).map f :=
  lift_map_Q _ _ f

omit [CategoryWithCofibrations D] [HasInitial D] [ABCPrecofibrationCategory D] in
theorem derivedV₂_map_Q {B B' : N} (g : B ⟶ B') :
    (derivedV₂ v₂ hv₂).map ((weakEquivalences N).Q.map g) = (weakEquivalences D).Q.map (v₂.map g) :=
  lift_map_Q _ _ g

include hζ₁ hζ₂ in
theorem unit_naturality_core {X Y : D} (f : X ⟶ Y) :
    (weakEquivalences D).Q.map f ≫ (inv ((weakEquivalences D).Q.map (p Y)) ≫
      (weakEquivalences D).Q.map (θ F v₁ v₂ ζ (P Y))) =
      (inv ((weakEquivalences D).Q.map (p X)) ≫ (weakEquivalences D).Q.map (θ F v₁ v₂ ζ (P X))) ≫
        (derivedV₂ v₂ hv₂).map ((resR F v₁ hv₁ P p).map f) := by
  let φ := Classical.choice (ResolutionFraction.nonempty F (p X) (p Y) f)
  change _ = _ ≫ (derivedV₂ v₂ hv₂).map
    (φ.fraction.map (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁))
  have hs' : (derivedV₂ v₂ hv₂).map
        (φ.fraction.map (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁)) ≫
      (weakEquivalences D).Q.map (v₂.map (v₁.map φ.fraction.s)) =
      (weakEquivalences D).Q.map (v₂.map (v₁.map φ.fraction.f)) := by
    have h := congrArg (derivedV₂ v₂ hv₂).map
      (φ.fraction.map_comp_map_s (v₁ ⋙ (weakEquivalences N).Q) (inverts_v₁ v₁ hv₁))
    rw [Functor.map_comp] at h
    have e₁ := derivedV₂_map_Q v₂ hv₂ (v₁.map φ.fraction.s)
    have e₂ := derivedV₂_map_Q v₂ hv₂ (v₁.map φ.fraction.f)
    exact (congrArg (_ ≫ ·) e₁.symm).trans (h.trans e₂)
  have : IsIso ((weakEquivalences D).Q.map (v₂.map (v₁.map φ.fraction.s))) :=
    MorphismProperty.Q_inverts _ _ (hv₂ _ (hv₁ _ ⟨φ.fraction.hs⟩)).mem
  have : IsIso ((weakEquivalences D).Q.map φ.comparison) :=
    MorphismProperty.Q_inverts _ _ (inferInstance : WeakEquivalence φ.comparison).mem
  rw [← cancel_mono ((weakEquivalences D).Q.map (v₂.map (v₁.map φ.fraction.s))),
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, hs', ← Functor.map_comp,
    ← Functor.map_comp, ← θ_naturality F v₁ v₂ ζ hζ₁ hζ₂, ← θ_naturality F v₁ v₂ ζ hζ₁ hζ₂,
    Functor.map_comp, Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono ((weakEquivalences D).Q.map φ.comparison)]
  simp only [Category.assoc]
  rw [← Functor.map_comp (weakEquivalences D).Q (F.map φ.fraction.s), φ.denominator,
    ← Functor.map_comp (weakEquivalences D).Q (F.map φ.fraction.f), φ.numerator,
    Functor.map_comp, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]

include hζ₁ hζ₂ in
/-- The unit, on `D`: `ζ 1 ∘ (p X)⁻¹`. -/
noncomputable def unitAux :
    (weakEquivalences D).Q ⋙ 𝟭 _ ⟶
      (weakEquivalences D).Q ⋙ (derivedV₁ F v₁ hv₁ P p ⋙ derivedV₂ v₂ hv₂) where
  app X := (inv ((weakEquivalences D).Q.map (p X)) ≫
    (weakEquivalences D).Q.map (θ F v₁ v₂ ζ (P X)) :
      (weakEquivalences D).Q.obj X ⟶ (weakEquivalences D).Q.obj (v₂.obj (v₁.obj (P X))))
  naturality X Y f := by
    change (weakEquivalences D).Q.map f ≫ _ =
      _ ≫ (derivedV₂ v₂ hv₂).map ((derivedV₁ F v₁ hv₁ P p).map ((weakEquivalences D).Q.map f))
    rw [derivedV₁_map_Q]
    exact unit_naturality_core F v₁ v₂ hv₁ hv₂ ζ hζ₁ hζ₂ P p f

include hζ₁ hζ₂ in
theorem counit_naturality_core {B B' : N} (b : B ⟶ B') :
    (resR F v₁ hv₁ P p).map (v₂.map b) ≫
      (weakEquivalences N).Q.map ((ζ (P (v₂.obj B')) B').symm (p (v₂.obj B'))) =
      (weakEquivalences N).Q.map ((ζ (P (v₂.obj B)) B).symm (p (v₂.obj B))) ≫
        (weakEquivalences N).Q.map b := by
  rw [resR_map_counit F v₁ v₂ hv₁ ζ hζ₁ P p, ζ_symm_comp_right F v₁ v₂ ζ hζ₂,
    Functor.map_comp]

include hζ₁ hζ₂ in
/-- The counit, on `N`: `ζ⁻¹ (p (v₂ B))`. -/
noncomputable def counitAux :
    (weakEquivalences N).Q ⋙ (derivedV₂ v₂ hv₂ ⋙ derivedV₁ F v₁ hv₁ P p) ⟶
      (weakEquivalences N).Q ⋙ 𝟭 _ where
  app B := ((weakEquivalences N).Q.map ((ζ (P (v₂.obj B)) B).symm (p (v₂.obj B))) :
    (weakEquivalences N).Q.obj (v₁.obj (P (v₂.obj B))) ⟶ (weakEquivalences N).Q.obj B)
  naturality B B' b := by
    change (derivedV₁ F v₁ hv₁ P p).map ((derivedV₂ v₂ hv₂).map ((weakEquivalences N).Q.map b)) ≫
      _ = _ ≫ (weakEquivalences N).Q.map b
    rw [derivedV₂_map_Q, derivedV₁_map_Q]
    exact counit_naturality_core F v₁ v₂ hv₁ ζ hζ₁ hζ₂ P p b

include hζ₁ hζ₂ in
/-- **Theorem 5.8.3, case `t₂ = 1`.** A partial adjunction between `v₁` and `v₂`
relative to a cofibrant approximation `F` induces an adjunction
`derivedV₁ ⊣ derivedV₂` of the induced functors on homotopy categories. -/
noncomputable def partialAdjunction : derivedV₁ F v₁ hv₁ P p ⊣ derivedV₂ v₂ hv₂ where
  unit := natTransExtension (unitAux F v₁ v₂ hv₁ hv₂ ζ hζ₁ hζ₂ P p)
  counit := natTransExtension (counitAux F v₁ v₂ hv₁ hv₂ ζ hζ₁ hζ₂ P p)
  left_triangle_components := by
    rintro ⟨⟨X⟩⟩
    change (derivedV₁ F v₁ hv₁ P p).map
        ((natTransExtension (unitAux F v₁ v₂ hv₁ hv₂ ζ hζ₁ hζ₂ P p)).app
          ((weakEquivalences D).Q.obj X)) ≫
      (natTransExtension (counitAux F v₁ v₂ hv₁ hv₂ ζ hζ₁ hζ₂ P p)).app
        ((weakEquivalences N).Q.obj (v₁.obj (P X))) = 𝟙 _
    simp only [natTransExtension_app, NatTransExtension.app_eq]
    simp only [unitAux, counitAux, Functor.map_comp, Functor.map_inv, derivedV₁_map_Q]
    have : WeakEquivalence (𝟙 (F.obj (P X))) := ABCPrecofibrationCategory.weakEquivalence_of_isIso _
    let β := Classical.choice (ResolutionFraction.nonempty F (p (F.obj (P X)))
      (𝟙 (F.obj (P X))) (𝟙 (F.obj (P X))))
    rw [Category.assoc, resR_map_counit F v₁ v₂ hv₁ ζ hζ₁ P p,
      ← restriction_map_counit F v₁ v₂ hv₁ ζ hζ₁ P p β,
      restriction_map_eq F v₁ hv₁ P p X β]
    simp [θ]
  right_triangle_components := by
    rintro ⟨⟨B⟩⟩
    change (natTransExtension (unitAux F v₁ v₂ hv₁ hv₂ ζ hζ₁ hζ₂ P p)).app
        ((weakEquivalences D).Q.obj (v₂.obj B)) ≫
      (derivedV₂ v₂ hv₂).map ((natTransExtension (counitAux F v₁ v₂ hv₁ hv₂ ζ hζ₁ hζ₂ P p)).app
        ((weakEquivalences N).Q.obj B)) = 𝟙 _
    simp only [natTransExtension_app, NatTransExtension.app_eq]
    simp only [unitAux, counitAux, derivedV₂_map_Q, Category.assoc, ← Functor.map_comp]
    have h : θ F v₁ v₂ ζ (P (v₂.obj B)) ≫ v₂.map ((ζ _ _).symm (p (v₂.obj B))) =
        p (v₂.obj B) := by
      rw [θ, ← hζ₂, Category.id_comp, Equiv.apply_symm_apply]
    rw [h, IsIso.inv_hom_id]

end IsCofibrantApproximation

end ABCCofibrations
