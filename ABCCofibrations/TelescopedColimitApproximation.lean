/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedColimitDiagrams
public import ABCCofibrations.CofibrantApproximationDerived

/-! # Lemma 9.6.2′(1)(b) and the total left derived functor of `colim^u`

Let `u : D₁ ⥤ D₂`. On cofibrant restricted Reedy `Ẽ₁`-diagrams, `colim_q` lands in
`ColimDiagram u M = M^{D₁}_{colim u}` (`colimU`), and it is a cofibrant approximation
of that precofibration category (`isCofibrantApproximation_colimU`, Lemma
9.6.2′(1)(b)). Since `colim^u colim_q ≅ colim_{q ⋙ u}` preserves weak equivalences
between Reedy cofibrant diagrams, Theorem 6.2.2 gives the total left derived
functor of `colim^u : M^{D₁}_{colim u} ⥤ M^{D₂}`
(`exists_totalLeftDerivedFunctor_colim`). Its counit is invertible on the image of
`colim_q`.

Assumes CF5, T3c and two out of six; CF6 is not used. This differs from the
paper's Lemma 9.6.2 and Theorem 9.6.3, which assume CF6 and use Δ′D.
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
  [ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D₁) M)]
  [IsPrecofibrationClosed (restrictedProperty D₁ M)]

include h5 in
theorem hasLanQu (X : Source D₁ M) : (qu u).HasPointwiseLeftKanExtension (und X) := by
  obtain ⟨_, hX⟩ := isReedyCofibrant_und X
  exact (exists_lan_qu u h5 (und X) hX).1

/-- **`colim_q` into `M^{D₁}_{colim u}`.** -/
noncomputable def colimU : Source D₁ M ⥤ ColimDiagram u M where
  obj X :=
    haveI := hasLan h5 X
    haveI := hasLanQu u h5 X
    lanObj u (und X)
  map {X Y} f :=
    haveI := hasLan h5 X
    haveI := hasLanQu u h5 X
    haveI := hasLan h5 Y
    haveI := hasLanQu u h5 Y
    lanObjMap u f.hom.hom
  map_id X := by
    have := hasLan h5 X
    exact ObjectProperty.hom_ext _ (pointwiseLeftKanMap_id _ _)
  map_comp {X Y Z} f g := by
    have := hasLan h5 X
    have := hasLan h5 Y
    have := hasLan h5 Z
    exact ObjectProperty.hom_ext _ (pointwiseLeftKanMap_comp _ f.hom.hom g.hom.hom)

/-- `colim_q` into `M^{D₁}` is `colimU` followed by the inclusion. -/
theorem colimU_comp_ι : colimU u h5 ⋙ (hasLanProperty u M).ι = colimFunctor h5 := rfl

/-- **CFA1**, initial object. -/
theorem preservesInitial_colimU :
    PreservesColimit (Functor.empty.{0} (Source D₁ M)) (colimU u h5) := by
  have := hasLan h5 (⊥_ (Source D₁ M))
  apply preservesColimit_of_preserves_colimit_cocone (initialIsInitial (C := Source D₁ M))
  exact (isColimitMapCoconeEmptyCoconeEquiv (colimU u h5) _).symm
    (IsInitial.isInitialOfObj (hasLanProperty u M).ι _
      (isInitialLeftKanExtension (telescopedTerminal D₁) isInitial_und_initial))

/-- **CFA1**, cofibrations. -/
theorem cofibration_colimU_map {X Y : Source D₁ M} (f : X ⟶ Y) [Cofibration f] :
    Cofibration ((colimU u h5).map f) := by
  have := hasLan h5 X
  have := hasLanQu u h5 X
  have := hasLan h5 Y
  have := hasLanQu u h5 Y
  obtain ⟨_, _, hf⟩ := isReedyCofibration_of_cofibration f
  exact cofibration_lanObjMap u h5 hf

variable (h5t : TrivialCoproductAxiom.{0} M)
  (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
  (hT : Zigzag.ConstantTelescopeAxiom M)

include h5t h26 hT in
/-- **CFA2.** -/
theorem weakEquivalence_colimU_map_iff {X Y : Source D₁ M} (f : X ⟶ Y) :
    WeakEquivalence ((colimU u h5).map f) ↔ WeakEquivalence f := by
  rw [RelativeColimit.weakEquivalence_iff, ← weakEquivalence_colimFunctor_map_iff h5 h5t h26 hT f]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.mem⟩

/-- **CFA3.** -/
theorem isPushout_colimU_map {A B E P : Source D₁ M} {i : A ⟶ B} {j : A ⟶ E}
    {k : B ⟶ P} {l : E ⟶ P} [Cofibration i] [Cofibration j] (h : IsPushout i j k l) :
    IsPushout ((colimU u h5).map i) ((colimU u h5).map j) ((colimU u h5).map k)
      ((colimU u h5).map l) :=
  IsPushout.of_map_of_faithful (hasLanProperty u M).ι (isPushout_colimFunctor_map h5 h)

include h5t h26 hT in
/-- **CFA4.** -/
theorem factorization_colimU {A : Source D₁ M} {B : ColimDiagram u M}
    (f : (colimU u h5).obj A ⟶ B) :
    ∃ (Z : Source D₁ M) (i : A ⟶ Z) (p : (colimU u h5).obj Z ⟶ B),
      Cofibration i ∧ WeakEquivalence p ∧ (colimU u h5).map i ≫ p = f := by
  obtain ⟨Z, i, p, hi, hp, hfac⟩ :=
    factorization_colimFunctor h5 h5t h26 hT (B := (diag B : PointwiseDiagram D₁ M)) f.hom
  exact ⟨Z, i, ObjectProperty.homMk p, hi, (RelativeColimit.weakEquivalence_iff _).2 hp.mem,
    ObjectProperty.hom_ext _ hfac⟩

include h5t h26 hT in
/-- **Lemma 9.6.2′(1)(b).** Assume CF5, T3c and two out of six. On cofibrant
restricted Reedy `Ẽ₁`-diagrams, `colim_q` is a cofibrant approximation of
`M^{D₁}_{colim u}`. CF6 is not used. -/
theorem isCofibrantApproximation_colimU [ABCPrecofibrationCategory (ColimDiagram u M)] :
    IsCofibrantApproximation (colimU u h5) where
  source_cofibrant _ := inferInstance
  preservesInitial := preservesInitial_colimU u h5
  map_cofibration i _ := cofibration_colimU_map u h5 i
  weakEquivalence_map_iff f := weakEquivalence_colimU_map_iff u h5 h5t h26 hT f
  map_isPushout h := isPushout_colimU_map u h5 h
  factorization f := factorization_colimU u h5 h5t h26 hT f

/-- **The relative colimit functor** `colim^u : M^{D₁}_{colim u} ⥤ M^{D₂}`. -/
noncomputable def colimFunctorU : ColimDiagram u M ⥤ PointwiseDiagram D₂ M where
  obj X := (lan X : D₂ ⥤ M)
  map f := lanMap f
  map_id := lanMap_id
  map_comp := lanMap_comp

include h5t in
/-- `colim^u colim_q` sends trivial cofibrations to pointwise weak equivalences. -/
theorem weakEquivalence_colimFunctorU_map_colimU_map {A B : Source D₁ M} (i : A ⟶ B)
    [WeakEquivalence i] : WeakEquivalence ((colimFunctorU u).map ((colimU u h5).map i)) := by
  have := hasLan h5 A
  have := hasLanQu u h5 A
  have := hasLan h5 B
  have := hasLanQu u h5 B
  obtain ⟨_, hAR⟩ := isReedyCofibrant_und A
  obtain ⟨_, hBR⟩ := isReedyCofibrant_und B
  exact ⟨fun d ↦ weakEquivalence_lanMap_lanObjMap u h5 h5t hAR hBR i.hom.hom
    ((weakEquivalence_source_iff i).1 inferInstance) d⟩

include h5t h26 hT in
/-- **The homotopy colimit along `u`** (Theorem 9.6.3′, existence, in the form of
Lemma 9.6.2′ and Theorem 6.2.2). Assume CF5, T3c and two out of six. For any
localizations `L` of `M^{D₁}_{colim u}` and `R` of `M^{D₂}`, `colim^u` has a total
left derived functor `𝕃colim^u`, whose counit is invertible on `colim_q` of
cofibrant restricted Reedy `Ẽ₁`-diagrams. CF6 is not used. -/
theorem exists_totalLeftDerivedFunctor_colim [ABCPrecofibrationCategory (ColimDiagram u M)]
    {E H : Type*} [Category E] [Category H] (L : ColimDiagram u M ⥤ E)
    [L.IsLocalization (weakEquivalences (ColimDiagram u M))] (R : PointwiseDiagram D₂ M ⥤ H)
    [R.IsLocalization (weakEquivalences (PointwiseDiagram D₂ M))] :
    ∃ (LU : E ⥤ H) (ε : L ⋙ LU ⟶ colimFunctorU u ⋙ R),
      LU.IsLeftDerivedFunctor ε (weakEquivalences (ColimDiagram u M)) ∧
        ∀ A : Source D₁ M, IsIso (ε.app ((colimU u h5).obj A)) := by
  have := isCofibrantApproximation_colimU u h5 h5t h26 hT
  exact IsCofibrantApproximation.exists_totalLeftDerivedFunctor_of_map_trivialCofibrations
    (colimU u h5) (colimFunctorU u)
    (fun i ↦ weakEquivalence_colimFunctorU_map_colimU_map u h5 h5t i) L R

end TelescopedResolution

end ABCCofibrations
