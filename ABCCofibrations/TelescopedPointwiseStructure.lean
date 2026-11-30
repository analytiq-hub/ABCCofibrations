/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedResolutionEquivalences
public import ABCCofibrations.PointwiseArbitraryCofibrationCategory
public import ABCCofibrations.ReedySmallFactorization
public import ABCCofibrations.PointwiseCoproductAxioms

/-! # Theorem 9.5.5′: the pointwise structure without CF6

Let `M` satisfy CF1–CF4 and CF5, and assume T3c and two out of six. For any small
`D`, the diagrams `D ⥤ M` with pointwise weak equivalences and pointwise
cofibrations satisfy CF1–CF4 (`precofibrationCategory_telescoped`), and CF5
(`cofibrationAxioms_telescoped`, with `PointwiseCoproductAxioms.lean`).

CF1–CF3 are pointwise. CF4 follows `PointwiseArbitraryCofibrationCategory.lean`,
with the telescoped resolution `Ẽ = T(Δ′D)` in place of Δ′D. For `f : A ⟶ B` with
`A` pointwise cofibrant:

1. take a Reedy cofibrant replacement `a : X₁ ⟶ q* A`, and factor `X₁ ⟶ q* B` as a
   Reedy cofibration `f₁ : X₁ ⟶ Y₁` followed by a levelwise weak equivalence `r₁`
   (`reedy_factorization_small`, which uses CF5 but not CF6);
2. `X₁` and `Y₁` are restricted, by 2-out-of-3;
3. the left Kan extensions along `q` give a pointwise cofibration
   `Lan f₁ : Lan X₁ ⟶ Lan Y₁` (Thm. 9.4.2(1)(b) for `q`) and adjoint maps
   `a' : Lan X₁ ⟶ A`, `r₁' : Lan Y₁ ⟶ B`, which are pointwise weak equivalences by
   Proposition 9.5.4′(a);
4. push out `Lan f₁` along `a'`. The cobase change `A ⟶ P` is a pointwise
   cofibration, and `P ⟶ B` is a pointwise weak equivalence.

This differs from the paper's Theorem 9.5.5, which assumes CF6 and uses Δ′D.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

variable {D : Type} [SmallCategory D] {M : Type u} [Category.{v} M]
  [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M]

namespace TelescopedResolution

/-- A diagram levelwise weakly equivalent to a restricted diagram is restricted. -/
theorem isTelescopedRestricted_of_weakEquivalence {X X' : TelescopedResolution D ⥤ M}
    (a : X ⟶ X') (ha : ∀ t, WeakEquivalence (a.app t)) (hX' : IsTelescopedRestricted X') :
    IsTelescopedRestricted X := by
  intro s t g hg
  have := ha s
  have := ha t
  have := hX' g hg
  have : WeakEquivalence (X.map g ≫ a.app t) := by
    rw [a.naturality]
    infer_instance
  exact weakEquivalence_of_postcomp _ (a.app t)

section Lan

variable {X : TelescopedResolution D ⥤ M} [(telescopedTerminal D).HasPointwiseLeftKanExtension X]

/-- The adjoint `colim_q X ⟶ Y` of a map `X ⟶ q* Y`. -/
noncomputable def lanDesc {Y : D ⥤ M} (a : X ⟶ telescopedTerminal D ⋙ Y) :
    (telescopedTerminal D).leftKanExtension X ⟶ Y :=
  ((telescopedTerminal D).leftKanExtension X).descOfIsLeftKanExtension
    ((telescopedTerminal D).leftKanExtensionUnit X) Y a

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
@[reassoc]
theorem lanDesc_unit {Y : D ⥤ M} (a : X ⟶ telescopedTerminal D ⋙ Y)
    (t : TelescopedResolution D) :
    ((telescopedTerminal D).leftKanExtensionUnit X).app t ≫
      (lanDesc a).app ((telescopedTerminal D).obj t) = a.app t :=
  Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ _

end Lan

variable (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)
  (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
  (hT : Zigzag.ConstantTelescopeAxiom M)

include h5 h5t h26 hT in
/-- For Reedy cofibrant restricted `X`, the adjoint of a levelwise weak
equivalence `X ⟶ q* Y` is a pointwise weak equivalence (Proposition 9.5.4′(a)). -/
theorem weakEquivalence_lanDesc (X : TelescopedResolution D ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hXR : IsReedyCofibrant X)
    (hX : IsTelescopedRestricted X) [(telescopedTerminal D).HasPointwiseLeftKanExtension X]
    {Y : D ⥤ M} (a : X ⟶ telescopedTerminal D ⋙ Y) (ha : ∀ t, WeakEquivalence (a.app t))
    (d : D) : WeakEquivalence ((lanDesc a).app d) := by
  obtain ⟨_, hu⟩ := weakEquivalence_leftKanExtensionUnit h5 h5t h26 hT X hXR hX
  have := hu d
  have := ha (point d (Zigzag.a 0))
  have : WeakEquivalence (((telescopedTerminal D).leftKanExtensionUnit X).app
      (point d (Zigzag.a 0)) ≫ (lanDesc a).app
        ((telescopedTerminal D).obj (point d (Zigzag.a 0)))) := by
    rw [lanDesc_unit a (point d (Zigzag.a 0))]
    infer_instance
  have h2 : WeakEquivalence ((lanDesc a).app
      ((telescopedTerminal D).obj (point d (Zigzag.a 0)))) :=
    weakEquivalence_of_precomp
      (((telescopedTerminal D).leftKanExtensionUnit X).app (point d (Zigzag.a 0))) _
  exact h2

end TelescopedResolution

namespace PointwiseDiagram

open TelescopedResolution

variable (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)
  (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
  (hT : Zigzag.ConstantTelescopeAxiom M)

include h5 h5t h26 hT in
/-- **Theorem 9.5.5′, CF4.** Factorization in the pointwise structure on `D ⥤ M`,
for an arbitrary small `D`, assuming CF5, T3c and two out of six, without CF6. -/
theorem factorization_telescoped {A B : PointwiseDiagram D M} (f : A ⟶ B)
    [hA : IsCofibrant A] :
    ∃ (Z : PointwiseDiagram D M) (i : A ⟶ Z) (p : Z ⟶ B),
      Cofibration i ∧ WeakEquivalence p ∧ i ≫ p = f := by
  let q := telescopedTerminal D
  let A₀ : D ⥤ M := A
  let B₀ : D ⥤ M := B
  let f₀ : A₀ ⟶ B₀ := f
  let R := ReedyDiagram (TelescopedResolution D) M
  let PA : R := q ⋙ A₀
  let Pf : (q ⋙ A₀ : TelescopedResolution D ⥤ M) ⟶ q ⋙ B₀ := Functor.whiskerLeft q f₀
  -- A Reedy cofibrant replacement of `q* A`.
  obtain ⟨X₁, _, _, a, hi, ha, -⟩ := reedy_factorization_small h5
    (X := (⊥_ R : TelescopedResolution D ⥤ M)) ReedyDiagram.isReedyCofibrant_initial
    (initial.to PA)
  have hX₁R : IsReedyCofibrant X₁ := hi.2.1
  -- A Reedy factorization of `X₁ ⟶ q* B`.
  obtain ⟨Y₁, _, f₁, r₁, hf₁R, hr₁, hfac⟩ := reedy_factorization_small h5 hX₁R (a ≫ Pf)
  have hY₁R : IsReedyCofibrant Y₁ := hf₁R.2.1
  have hXres : IsTelescopedRestricted X₁ :=
    isTelescopedRestricted_of_weakEquivalence (X' := q ⋙ A₀) a ha
      (isTelescopedRestricted_comp A₀)
  have hYres : IsTelescopedRestricted Y₁ :=
    isTelescopedRestricted_of_weakEquivalence (X' := q ⋙ B₀) r₁ hr₁
      (isTelescopedRestricted_comp B₀)
  obtain ⟨hKX, hKY, hcofL⟩ := TelescopedResolution.cofibration_pointwiseLeftKanMap h5 hf₁R
  obtain ⟨_, hLXcof⟩ := TelescopedResolution.reedyCofibrant_leftKanExtension h5 X₁ hX₁R
  let gL := pointwiseLeftKanMap q f₁
  let a' : q.leftKanExtension X₁ ⟶ A₀ := lanDesc (Y := A₀) a
  let r₁' : q.leftKanExtension Y₁ ⟶ B₀ := lanDesc (Y := B₀) r₁
  have ha'w (d : D) : WeakEquivalence (a'.app d) :=
    weakEquivalence_lanDesc h5 h5t h26 hT X₁ hX₁R hXres (Y := A₀) a ha d
  have hr₁'w (d : D) : WeakEquivalence (r₁'.app d) :=
    weakEquivalence_lanDesc h5 h5t h26 hT Y₁ hY₁R hYres (Y := B₀) r₁ hr₁ d
  have hw : gL ≫ r₁' = a' ≫ f₀ := by
    apply (q.leftKanExtension X₁).hom_ext_of_isLeftKanExtension (q.leftKanExtensionUnit X₁)
    ext x
    change (q.leftKanExtensionUnit X₁).app x ≫ gL.app (q.obj x) ≫ r₁'.app (q.obj x) =
      (q.leftKanExtensionUnit X₁).app x ≫ a'.app (q.obj x) ≫ f₀.app (q.obj x)
    rw [pointwiseLeftKanMap_unit_assoc]
    refine ((congrArg (f₁.app x ≫ ·) (lanDesc_unit (Y := B₀) r₁ x)).trans ?_).trans
      (lanDesc_unit_assoc (Y := A₀) a x (f₀.app (q.obj x))).symm
    exact congrArg (fun φ ↦ NatTrans.app φ x) hfac
  have hp (e : D) : HasPushout (gL.app e) (a'.app e) := by
    have := hcofL e
    have := hLXcof e
    have := (isCofibrant_iff A).1 hA e
    exact hasPushout _ _
  have hpo : HasPushout gL a' := hasPushout_of_pointwise gL a' hp
  have hT' (e : D) := isPushout_app (IsPushout.of_hasPushout gL a') hp e
  refine ⟨(pushout gL a' : D ⥤ M), @pushout.inr (D ⥤ M) _ _ _ _ gL a' hpo,
    @pushout.desc (D ⥤ M) _ _ _ _ _ gL a' hpo r₁' f₀ hw, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩,
    @pushout.inr_desc (D ⥤ M) _ _ _ _ _ gL a' hpo r₁' f₀ hw⟩
  · have := hcofL e
    have := hLXcof e
    have := (isCofibrant_iff A).1 hA e
    exact cofibration_of_isPushout (hT' e)
  · have := hcofL e
    have := hLXcof e
    have := (isCofibrant_iff A).1 hA e
    have := ha'w e
    have : WeakEquivalence ((pushout.inl gL a').app e) :=
      weakEquivalence_of_isPushout_of_cofibration (hT' e)
    have : WeakEquivalence ((pushout.inl gL a').app e ≫
        (@pushout.desc (D ⥤ M) _ _ _ _ _ gL a' hpo r₁' f₀ hw).app e) := by
      rw [← NatTrans.comp_app, @pushout.inl_desc (D ⥤ M) _ _ _ _ _ gL a' hpo r₁' f₀ hw]
      exact hr₁'w e
    exact weakEquivalence_of_precomp ((pushout.inl gL a').app e) _

include h5 h5t h26 hT in
/-- **Theorem 9.5.5′**, CF1–CF4. Let `M` satisfy CF1–CF4 and CF5, and assume T3c
and two out of six. For any small `D`, the diagrams `D ⥤ M` with pointwise weak
equivalences and pointwise cofibrations satisfy CF1–CF4. CF6 is not used. -/
theorem precofibrationCategory_telescoped :
    ABCPrecofibrationCategory (PointwiseDiagram D M) where
  initial_cofibrant := (isCofibrant_iff _).2 fun e ↦ by
    let i := (isInitialInitialObj (M := M) e).uniqueUpToIso initialIsInitial
    have := cofibration_of_isIso i.inv
    exact cofibrant_target i.inv
  cofibrations_comp := ⟨fun f g hf hg e ↦ by
    have := hf e
    have := hg e
    change Cofibration (NatTrans.app f e ≫ NatTrans.app g e)
    infer_instance⟩
  weakEquivalence_of_isIso {X Y} f hf := ⟨fun e ↦ by
    have : @IsIso (D ⥤ M) _ X Y f := hf
    have : IsIso (NatTrans.app f e) := NatIso.isIso_app_of_isIso f e
    exact weakEquivalence_of_isIso _⟩
  cofibration_of_isIso {X Y} f hf hX := ⟨fun e ↦ by
    have : @IsIso (D ⥤ M) _ X Y f := hf
    have : IsIso (NatTrans.app f e) := NatIso.isIso_app_of_isIso f e
    have := (isCofibrant_iff X).1 hX e
    exact cofibration_of_isIso _⟩
  weakEquivalences_twoOutOfThree := inferInstance
  hasPushout i f hA hC hi := hasPushout_of_pointwise i f (hasPushout_of_cofibrant i f)
  cofibration_of_isPushout {A B C E i f g j} h hA hC hi := ⟨fun e ↦ by
    have hT := isPushout_app h (hasPushout_of_cofibrant i f) e
    have := (isCofibrant_iff A).1 hA e
    have := (isCofibrant_iff C).1 hC e
    have : Cofibration (NatTrans.app i e) := hi.mem e
    exact cofibration_of_isPushout hT⟩
  weakEquivalence_of_isPushout {A B C E i f g j} h hA hC hi hw := ⟨fun e ↦ by
    have hT := isPushout_app h (hasPushout_of_cofibrant i f) e
    have := (isCofibrant_iff A).1 hA e
    have := (isCofibrant_iff C).1 hC e
    have : Cofibration (NatTrans.app i e) := hi.mem e
    have : WeakEquivalence (NatTrans.app i e) := hw.mem e
    exact weakEquivalence_of_isPushout hT⟩
  factorization f _ := factorization_telescoped h5 h5t h26 hT f

include h5 h5t h26 hT in
/-- **Theorem 9.5.5′.** Let `M` satisfy CF1–CF4 and CF5, and assume T3c and two
out of six. For any small `D`, the diagrams `D ⥤ M` with pointwise weak
equivalences and pointwise cofibrations satisfy CF1–CF5. CF6 is not used. -/
theorem cofibrationAxioms_telescoped :
    ABCPrecofibrationCategory (PointwiseDiagram D M) ∧
      CoproductCofibrationAxiom.{0} (PointwiseDiagram D M) ∧
      TrivialCoproductAxiom.{0} (PointwiseDiagram D M) :=
  ⟨precofibrationCategory_telescoped h5 h5t h26 hT, coproductCofibrationAxiom h5,
    trivialCoproductAxiom h5 h5t⟩

end PointwiseDiagram

end ABCCofibrations
