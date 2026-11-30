/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.PointwiseCofibrationCategory
public import ABCCofibrations.SmallSums

/-! # CF5 for pointwise diagrams

If a precofibration category `M` satisfies CF5 (`CoproductCofibrationAxiom` and
`TrivialCoproductAxiom`), so does the category of diagrams `D ⥤ M` with pointwise
cofibrations and weak equivalences, for any small `D`. Coproducts of pointwise
cofibrant diagrams are computed pointwise. CF6 is not used.

This is the CF5 part of Theorem 9.5.5′ in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§5).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w s v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace PointwiseDiagram

variable {D : Type w} [SmallCategory D] {M : Type u} [Category.{v} M]
  [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

variable (h5 : CoproductCofibrationAxiom.{s} M)
include h5

/-- The individual coproducts needed for a coproduct of cofibrant diagrams. -/
lemma hasCoproduct_evaluations' {ι : Type s} (A : ι → PointwiseDiagram D M)
    (hA : ∀ i, IsCofibrant (A i)) (e : D) :
    HasColimit ((Discrete.functor (fun i ↦ (A i : D ⥤ M))).flip.obj e) := by
  let : HasColimit (Discrete.functor
      (((Discrete.functor (fun i ↦ (A i : D ⥤ M))).flip.obj e).obj ∘ Discrete.mk)) :=
    h5.hasCoproduct _ (fun i ↦ (isCofibrant_iff _).1 (hA i) e)
  exact hasColimit_of_iso Discrete.natIsoFunctor

omit h5 in
/-- The target of a pointwise cofibration with pointwise cofibrant source is
pointwise cofibrant. -/
lemma isCofibrant_target {A B : PointwiseDiagram D M} (f : A ⟶ B) (hA : IsCofibrant A)
    (hf : Cofibration f) : IsCofibrant B :=
  (isCofibrant_iff _).2 fun e ↦ by
    have := (isCofibrant_iff _).1 hA e
    have : Cofibration (NatTrans.app f e) := hf.mem e
    exact cofibrant_target (NatTrans.app f e)

/-- **CF5(1) for pointwise diagrams.** -/
theorem coproductCofibrationAxiom : CoproductCofibrationAxiom.{s} (PointwiseDiagram D M) where
  hasCoproduct A hA := by
    have := hasCoproduct_evaluations' h5 A hA
    exact @functorCategoryHasColimit _ _ _ _ _ _
      (Discrete.functor (fun i ↦ (A i : D ⥤ M))) this
  coproduct_cofibrant A hA _ := by
    have hEvalA := hasCoproduct_evaluations' h5 A hA
    apply (isCofibrant_iff _).2
    intro e
    let U : PointwiseDiagram D M ⥤ M := (evaluation D M).obj e
    have : HasCoproduct (fun i ↦ U.obj (A i)) :=
      h5.hasCoproduct _ (fun i ↦ (isCofibrant_iff _).1 (hA i) e)
    have := h5.coproduct_cofibrant (fun i ↦ U.obj (A i))
      (fun i ↦ (isCofibrant_iff _).1 (hA i) e)
    have : PreservesColimit (Discrete.functor A) U :=
      @evaluation_preservesColimit _ _ _ _ _ _
        (Discrete.functor (fun i ↦ (A i : D ⥤ M))) hEvalA e
    have := cofibration_of_isIso (sigmaComparison U A)
    exact cofibrant_target (sigmaComparison U A)
  coproduct_cofibration {ι A B} f hA hf _ _ := by
    have hB (i) : IsCofibrant (B i) := isCofibrant_target (f i) (hA i) (hf i)
    have hEvalA := hasCoproduct_evaluations' h5 A hA
    have hEvalB := hasCoproduct_evaluations' h5 B hB
    refine ⟨fun e ↦ ?_⟩
    let U : PointwiseDiagram D M ⥤ M := (evaluation D M).obj e
    have : HasCoproduct (fun i ↦ U.obj (A i)) :=
      h5.hasCoproduct _ (fun i ↦ (isCofibrant_iff _).1 (hA i) e)
    have : HasCoproduct (fun i ↦ U.obj (B i)) :=
      h5.hasCoproduct _ (fun i ↦ (isCofibrant_iff _).1 (hB i) e)
    have : PreservesColimit (Discrete.functor A) U :=
      @evaluation_preservesColimit _ _ _ _ _ _
        (Discrete.functor (fun i ↦ (A i : D ⥤ M))) hEvalA e
    have : PreservesColimit (Discrete.functor B) U :=
      @evaluation_preservesColimit _ _ _ _ _ _
        (Discrete.functor (fun i ↦ (B i : D ⥤ M))) hEvalB e
    have := h5.coproduct_cofibrant (fun i ↦ U.obj (A i))
      (fun i ↦ (isCofibrant_iff _).1 (hA i) e)
    have := h5.coproduct_cofibration (fun i ↦ U.map (f i))
      (fun i ↦ (isCofibrant_iff _).1 (hA i) e) (fun i ↦ (hf i).mem e)
    have := cofibration_of_isIso (sigmaComparison U A)
    have := cofibrant_target (sigmaComparison U A)
    have := cofibration_of_isIso (inv (sigmaComparison U A))
    have := cofibrant_target (Limits.Sigma.map (fun i ↦ U.map (f i)))
    have := cofibration_of_isIso (sigmaComparison U B)
    change Cofibration (U.map (Limits.Sigma.map f))
    rw [show U.map (Limits.Sigma.map f) = inv (sigmaComparison U A) ≫
      Limits.Sigma.map (fun i ↦ U.map (f i)) ≫ sigmaComparison U B by
        rw [← sigmaComparison_map U f, IsIso.inv_hom_id_assoc]]
    infer_instance

/-- **CF5(2) for pointwise diagrams.** -/
theorem trivialCoproductAxiom (h5t : TrivialCoproductAxiom.{s} M) :
    TrivialCoproductAxiom.{s} (PointwiseDiagram D M) := by
  intro ι A B f _ _ hA hf hw
  have hB (i) : IsCofibrant (B i) := isCofibrant_target (f i) (hA i) (hf i)
  have hEvalA := hasCoproduct_evaluations' h5 A hA
  have hEvalB := hasCoproduct_evaluations' h5 B hB
  refine ⟨fun e ↦ ?_⟩
  let U : PointwiseDiagram D M ⥤ M := (evaluation D M).obj e
  have : HasCoproduct (fun i ↦ U.obj (A i)) :=
    h5.hasCoproduct _ (fun i ↦ (isCofibrant_iff _).1 (hA i) e)
  have : HasCoproduct (fun i ↦ U.obj (B i)) :=
    h5.hasCoproduct _ (fun i ↦ (isCofibrant_iff _).1 (hB i) e)
  have : PreservesColimit (Discrete.functor A) U :=
    @evaluation_preservesColimit _ _ _ _ _ _
      (Discrete.functor (fun i ↦ (A i : D ⥤ M))) hEvalA e
  have : PreservesColimit (Discrete.functor B) U :=
    @evaluation_preservesColimit _ _ _ _ _ _
      (Discrete.functor (fun i ↦ (B i : D ⥤ M))) hEvalB e
  have := h5t (fun i ↦ U.map (f i))
    (fun i ↦ (isCofibrant_iff _).1 (hA i) e) (fun i ↦ (hf i).mem e)
    (fun i ↦ (hw i).mem e)
  have := weakEquivalence_of_isIso (inv (sigmaComparison U A))
  have := weakEquivalence_of_isIso (sigmaComparison U B)
  change WeakEquivalence (U.map (Limits.Sigma.map f))
  rw [show U.map (Limits.Sigma.map f) = inv (sigmaComparison U A) ≫
    Limits.Sigma.map (fun i ↦ U.map (f i)) ≫ sigmaComparison U B by
      rw [← sigmaComparison_map U f, IsIso.inv_hom_id_assoc]]
  infer_instance

end PointwiseDiagram

end ABCCofibrations
