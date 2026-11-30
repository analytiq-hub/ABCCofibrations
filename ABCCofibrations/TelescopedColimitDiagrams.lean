/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.RelativeColimitDiagrams
public import ABCCofibrations.AdjunctionKan
public import ABCCofibrations.Extension

/-! # Lemma 9.6.2′ through the telescoped resolution

Let `u : D₁ ⥤ D₂` and let `q : Ẽ₁ ⥤ D₁` be the telescoped resolution of `D₁`. For
a Reedy cofibrant `Ẽ₁`-diagram `X`, both `colim_q X` and `colim_{q ⋙ u} X` exist
(Theorem 9.4.2′ for `q` and for `q ⋙ u`). Hence `colim_q X` has a relative
colimit along `u` (Proposition 4.3.3(2)), so it is an object `lanObj u X` of
`ColimDiagram u M`. Its relative colimit is canonically isomorphic to
`colim_{q ⋙ u} X` (`isIso_comparison`), compatibly with maps
(`lanMap_lanObjMap_comparison`). So `colim_q` of a Reedy cofibration is a
cofibration of `ColimDiagram u M` (`cofibration_lanObjMap`), and `colim_u colim_q`
of a levelwise weak equivalence is a pointwise weak equivalence
(`weakEquivalence_lanMap_lanObjMap`). CF6 is not used.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v w

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory RelativeColimit

namespace TelescopedResolution

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] (u : D₁ ⥤ D₂)
  {M : Type w} [Category.{v} M]

/-- The composite `q ⋙ u : Ẽ₁ ⥤ D₂`. -/
abbrev qu : TelescopedResolution D₁ ⥤ D₂ := telescopedTerminal D₁ ⋙ u

section Comparison

variable (X : TelescopedResolution D₁ ⥤ M)
  [(telescopedTerminal D₁).HasPointwiseLeftKanExtension X] [(qu u).HasPointwiseLeftKanExtension X]

/-- `colim_q X`, as an object of `ColimDiagram u M`. -/
noncomputable def lanObj : ColimDiagram u M :=
  ⟨(telescopedTerminal D₁).leftKanExtension X,
    (hasLeftKanExtension_comp_iff ((telescopedTerminal D₁).leftKanExtensionUnit X)).2
      inferInstance⟩

/-- The composite unit `X ⟶ (q ⋙ u)* colim_u colim_q X`. -/
noncomputable def compUnit : X ⟶ qu u ⋙ lan (lanObj u X) :=
  (telescopedTerminal D₁).leftKanExtensionUnit X ≫
    Functor.whiskerLeft (telescopedTerminal D₁) (unit (lanObj u X)) ≫
    (Functor.associator _ _ _).inv

instance : (lan (lanObj u X)).IsLeftKanExtension (compUnit u X) :=
  (isLeftKanExtension_comp_iff ((telescopedTerminal D₁).leftKanExtensionUnit X)
    (unit (lanObj u X))).1 inferInstance

/-- The comparison `colim_u colim_q X ⟶ colim_{q ⋙ u} X`. -/
noncomputable def comparison : lan (lanObj u X) ⟶ (qu u).leftKanExtension X :=
  (lan (lanObj u X)).descOfIsLeftKanExtension (compUnit u X) _ ((qu u).leftKanExtensionUnit X)

instance isIso_comparison : IsIso (comparison u X) :=
  (Functor.isLeftKanExtension_iff_isIso (comparison u X) (compUnit u X)
    ((qu u).leftKanExtensionUnit X) (Functor.descOfIsLeftKanExtension_fac _ _ _ _)).1
    inferInstance

theorem compUnit_comparison_app (t : TelescopedResolution D₁) :
    (compUnit u X).app t ≫ (comparison u X).app ((qu u).obj t) =
      ((qu u).leftKanExtensionUnit X).app t :=
  Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ _

theorem compUnit_app (t : TelescopedResolution D₁) :
    (compUnit u X).app t = ((telescopedTerminal D₁).leftKanExtensionUnit X).app t ≫
      (unit (lanObj u X)).app ((telescopedTerminal D₁).obj t) := by
  simp [compUnit]

end Comparison

variable {X Y : TelescopedResolution D₁ ⥤ M}
  [(telescopedTerminal D₁).HasPointwiseLeftKanExtension X] [(qu u).HasPointwiseLeftKanExtension X]
  [(telescopedTerminal D₁).HasPointwiseLeftKanExtension Y] [(qu u).HasPointwiseLeftKanExtension Y]

/-- `colim_q` of a map, in `ColimDiagram u M`. -/
noncomputable def lanObjMap (f : X ⟶ Y) : lanObj u X ⟶ lanObj u Y :=
  ObjectProperty.homMk (pointwiseLeftKanMap (telescopedTerminal D₁) f)

/-- The comparison is natural. -/
theorem lanMap_lanObjMap_comparison (f : X ⟶ Y) :
    lanMap (lanObjMap u f) ≫ comparison u Y =
      comparison u X ≫ pointwiseLeftKanMap (qu u) f := by
  apply (lan (lanObj u X)).hom_ext_of_isLeftKanExtension (compUnit u X)
  ext t
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  have h₁ := lanMap_unit (lanObjMap u f) ((telescopedTerminal D₁).obj t)
  have h₂ := pointwiseLeftKanMap_unit (telescopedTerminal D₁) f t
  have h₃ := compUnit_comparison_app u Y t
  have h₄ := compUnit_app u Y t
  have h₅ := compUnit_comparison_app u X t
  have h₆ := compUnit_app u X t
  have h₇ := pointwiseLeftKanMap_unit (qu u) f t
  erw [reassoc_of% h₅, h₇, h₆, Category.assoc]
  erw [reassoc_of% h₁]
  erw [reassoc_of% h₂]
  erw [← reassoc_of% h₄, h₃]

section Structure

variable [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] (h5 : CoproductCofibrationAxiom.{0} M)

include h5 in
/-- `colim_{q ⋙ u}` of a Reedy cofibrant diagram exists and is pointwise cofibrant. -/
theorem exists_lan_qu (X : TelescopedResolution D₁ ⥤ M) [∀ t, HasColimit (latchingDiagram X t)]
    (hX : IsReedyCofibrant X) :
    ∃ _ : (qu u).HasPointwiseLeftKanExtension X,
      ∀ d, IsCofibrant (((qu u).leftKanExtension X).obj d) :=
  Telescoped.reedyCofibrant_leftKanExtension_q (fun f ↦ resolutionDeg_cond D₁ f)
    (resolutionTerminal D₁ ⋙ u) h5 X hX

include h5 in
/-- `colim_q` of a Reedy cofibrant diagram is cofibrant in `ColimDiagram u M`. -/
theorem isCofibrant_lanObj (X : TelescopedResolution D₁ ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X)
    [(telescopedTerminal D₁).HasPointwiseLeftKanExtension X]
    [(qu u).HasPointwiseLeftKanExtension X] : IsCofibrant (lanObj u X) := by
  obtain ⟨_, hq⟩ := reedyCofibrant_leftKanExtension h5 X hX
  obtain ⟨_, hqu⟩ := exists_lan_qu u h5 X hX
  refine (RelativeColimit.isCofibrant_iff _).2 ⟨fun d ↦ hq d, fun d ↦ ?_⟩
  have := hqu d
  have := cofibration_of_isIso ((inv (comparison u X)).app d)
  exact cofibrant_target ((inv (comparison u X)).app d)

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
theorem lanMap_lanObjMap_eq (f : X ⟶ Y) : lanMap (lanObjMap u f) =
    comparison u X ≫ pointwiseLeftKanMap (qu u) f ≫ inv (comparison u Y) := by
  rw [← reassoc_of% (lanMap_lanObjMap_comparison u f), IsIso.hom_inv_id, Category.comp_id]

include h5 in
/-- `colim_q` of a Reedy cofibration is a cofibration of `ColimDiagram u M`. -/
theorem cofibration_lanObjMap [∀ t, HasColimit (latchingDiagram X t)]
    [∀ t, HasColimit (latchingDiagram Y t)] {f : X ⟶ Y} (hf : IsReedyCofibration f) :
    Cofibration (lanObjMap u f) := by
  obtain ⟨_, _, h₁⟩ := TelescopedResolution.cofibration_pointwiseLeftKanMap h5 hf
  obtain ⟨_, _, h₂⟩ := Telescoped.cofibration_pointwiseLeftKanMap_q
    (fun f ↦ resolutionDeg_cond D₁ f) (resolutionTerminal D₁ ⋙ u) h5 hf
  obtain ⟨-, hLX⟩ := (RelativeColimit.isCofibrant_iff _).1 (isCofibrant_lanObj u h5 X hf.1)
  refine (RelativeColimit.cofibration_iff _).2 ⟨fun d ↦ h₁ d, fun d ↦ ?_⟩
  rw [lanMap_lanObjMap_eq, NatTrans.comp_app, NatTrans.comp_app]
  have := hLX d
  have := cofibration_of_isIso ((comparison u X).app d)
  have := cofibrant_target ((comparison u X).app d)
  have : Cofibration ((pointwiseLeftKanMap (qu u) f).app d) := h₂ d
  have := cofibrant_target ((pointwiseLeftKanMap (qu u) f).app d)
  have := cofibration_of_isIso ((inv (comparison u Y)).app d)
  infer_instance

include h5 in
/-- `colim_u colim_q` of a levelwise weak equivalence of Reedy cofibrant diagrams is a
pointwise weak equivalence. -/
theorem weakEquivalence_lanMap_lanObjMap (h5t : TrivialCoproductAxiom.{0} M)
    [∀ t, HasColimit (latchingDiagram X t)] [∀ t, HasColimit (latchingDiagram Y t)]
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hf : ∀ t, WeakEquivalence (f.app t)) (d : D₂) :
    WeakEquivalence ((lanMap (lanObjMap u f)).app d) := by
  obtain ⟨_, _, h⟩ := Telescoped.weakEquivalence_pointwiseLeftKanMap_q
    (fun f ↦ resolutionDeg_cond D₁ f) (resolutionTerminal D₁ ⋙ u) h5 h5t hX hY f hf
  rw [lanMap_lanObjMap_eq, NatTrans.comp_app, NatTrans.comp_app]
  have := weakEquivalence_of_isIso ((comparison u X).app d)
  have : WeakEquivalence ((pointwiseLeftKanMap (qu u) f).app d) := h d
  have := weakEquivalence_of_isIso ((inv (comparison u Y)).app d)
  infer_instance

variable (h5t : TrivialCoproductAxiom.{0} M)
  (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
  (hT : Zigzag.ConstantTelescopeAxiom M)

include h5 h5t h26 hT in
/-- **Lemma 9.6.2′(1)(a), CF4.** Factorization in `ColimDiagram u M`, through the
telescoped resolution of `D₁`. -/
theorem factorization_colimDiagram {A B : ColimDiagram u M} (f : A ⟶ B) [hA : IsCofibrant A] :
    ∃ (Z : ColimDiagram u M) (i : A ⟶ Z) (p : Z ⟶ B),
      Cofibration i ∧ WeakEquivalence p ∧ i ≫ p = f := by
  let q := telescopedTerminal D₁
  let A₀ : D₁ ⥤ M := diag A
  let B₀ : D₁ ⥤ M := diag B
  let f₀ : A₀ ⟶ B₀ := f.hom
  let R := ReedyDiagram (TelescopedResolution D₁) M
  let PA : R := q ⋙ A₀
  obtain ⟨X₁, _, _, a, hi, ha, -⟩ := reedy_factorization_small h5
    (X := (⊥_ R : TelescopedResolution D₁ ⥤ M)) ReedyDiagram.isReedyCofibrant_initial
    (initial.to PA)
  have hX₁R : IsReedyCofibrant X₁ := hi.2.1
  obtain ⟨Y₁, _, f₁, r₁, hf₁R, hr₁, hfac⟩ :=
    reedy_factorization_small h5 hX₁R (a ≫ Functor.whiskerLeft q f₀)
  have hY₁R : IsReedyCofibrant Y₁ := hf₁R.2.1
  have hXres : IsTelescopedRestricted X₁ :=
    isTelescopedRestricted_of_weakEquivalence a ha (isTelescopedRestricted_comp A₀)
  have hYres : IsTelescopedRestricted Y₁ :=
    isTelescopedRestricted_of_weakEquivalence r₁ hr₁ (isTelescopedRestricted_comp B₀)
  obtain ⟨_, -⟩ := reedyCofibrant_leftKanExtension h5 X₁ hX₁R
  obtain ⟨_, -⟩ := reedyCofibrant_leftKanExtension h5 Y₁ hY₁R
  obtain ⟨_, -⟩ := exists_lan_qu u h5 X₁ hX₁R
  obtain ⟨_, -⟩ := exists_lan_qu u h5 Y₁ hY₁R
  let gL : lanObj u X₁ ⟶ lanObj u Y₁ := lanObjMap u f₁
  have : Cofibration gL := cofibration_lanObjMap u h5 hf₁R
  have : IsCofibrant (lanObj u X₁) := isCofibrant_lanObj u h5 X₁ hX₁R
  let a' : lanObj u X₁ ⟶ A := ObjectProperty.homMk (lanDesc (Y := A₀) a)
  let r₁' : lanObj u Y₁ ⟶ B := ObjectProperty.homMk (lanDesc (Y := B₀) r₁)
  have ha'w (d : D₁) : WeakEquivalence (a'.hom.app d) :=
    weakEquivalence_lanDesc h5 h5t h26 hT X₁ hX₁R hXres (Y := A₀) a ha d
  have hr₁'w (d : D₁) : WeakEquivalence (r₁'.hom.app d) :=
    weakEquivalence_lanDesc h5 h5t h26 hT Y₁ hY₁R hYres (Y := B₀) r₁ hr₁ d
  have hw : gL ≫ r₁' = a' ≫ f := by
    apply ObjectProperty.hom_ext
    apply (q.leftKanExtension X₁).hom_ext_of_isLeftKanExtension (q.leftKanExtensionUnit X₁)
    ext x
    change (q.leftKanExtensionUnit X₁).app x ≫
        (pointwiseLeftKanMap q f₁).app (q.obj x) ≫ (lanDesc (Y := B₀) r₁).app (q.obj x) =
      (q.leftKanExtensionUnit X₁).app x ≫ (lanDesc (Y := A₀) a).app (q.obj x) ≫ f₀.app (q.obj x)
    rw [pointwiseLeftKanMap_unit_assoc, lanDesc_unit]
    refine Eq.trans ?_ (lanDesc_unit_assoc (Y := A₀) a x (f₀.app (q.obj x))).symm
    exact congrArg (fun φ ↦ NatTrans.app φ x) hfac
  obtain ⟨E, g, j, h, -⟩ := exists_pushout gL a'
  refine ⟨E, j, h.desc r₁' f hw, cofibration_of_isPushout' h, ?_, h.inr_desc _ _ _⟩
  obtain ⟨hX₁, -⟩ := (RelativeColimit.isCofibrant_iff _).1 (isCofibrant_lanObj u h5 X₁ hX₁R)
  obtain ⟨hA₁, -⟩ := (RelativeColimit.isCofibrant_iff A).1 hA
  obtain ⟨hgL₁, -⟩ := (RelativeColimit.cofibration_iff gL).1 inferInstance
  have ha := isPushout_hom h
  have hp (d : D₁) : HasPushout (gL.hom.app d) (a'.hom.app d) := by
    have := hX₁ d
    have := hA₁ d
    have := hgL₁ d
    exact hasPushout _ _
  refine (RelativeColimit.weakEquivalence_iff _).2 fun d ↦ ?_
  have := hX₁ d
  have := hA₁ d
  have := hgL₁ d
  have := ha'w d
  have : WeakEquivalence (g.hom.app d) :=
    weakEquivalence_of_isPushout_of_cofibration (isPushout_app ha hp d)
  have := hr₁'w d
  have : WeakEquivalence (g.hom.app d ≫ (h.desc r₁' f hw).hom.app d) := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, h.inl_desc]
    exact hr₁'w d
  exact weakEquivalence_of_precomp (g.hom.app d) _

include h5 h5t h26 hT in
/-- **Lemma 9.6.2′(1)(a).** Assume CF5, T3c and two out of six. Then
`M^{D₁}_{colim u}` is a precofibration category. CF6 is not used. -/
theorem precofibrationCategory_colimDiagram :
    ABCPrecofibrationCategory (ColimDiagram u M) :=
  precofibrationCategory_of_factorization fun f ↦ factorization_colimDiagram u h5 h5t h26 hT f

end Structure

end TelescopedResolution

end ABCCofibrations
