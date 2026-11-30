/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.HomotopyColimitIdentification
public import ABCCofibrations.ConstantTelescopeProof

/-! # Homotopy colimits from CF1–CF5

Let `C` be a precofibration category satisfying CF5 (countable coproducts). Its
saturated structure `Saturated C` (same cofibrations, weak equivalences the maps
inverted in `ho C`) satisfies CF1–CF5 (Theorem 7.2.8), two out of six
(`saturated_twoOutOfSix`) and the constant telescope lemma
(`constantTelescopeAxiom_saturated`). So every hypothesis of Theorem 9.6.3′ is
discharged: homotopy colimits along every functor of small categories exist and are
left adjoint to `ho u*` (`homotopyColimit_exists_and_adjoint_of_CF5`). CF6 is not used.

The diagram categories carry the pointwise saturated weak equivalences.
-/

@[expose] public section

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory RelativeColimit TelescopedResolution

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C] [HasInitial C] [ABCPrecofibrationCategory C]

attribute [local instance] saturated_precofibrationCategory

/-- **Theorem 9.6.3′ from CF1–CF5.** Let `C` satisfy CF1–CF4 and CF5. In its
saturated structure, homotopy colimits along every functor `u : D₁ ⥤ D₂` of small
categories exist in the sense of Definition 9.6.1 (a right Kan extension in mathlib's
terminology) and are left adjoint to `ho u*`. No further hypothesis is assumed; CF6
is not used. -/
theorem homotopyColimit_exists_and_adjoint_of_CF5 {D₁ D₂ : Type} [SmallCategory D₁]
    [SmallCategory D₂] (u : D₁ ⥤ D₂) (h5 : CoproductCofibrationAxiom.{0} C)
    (h5t : TrivialCoproductAxiom.{0} C) :
    ∃ (L : (weakEquivalences (PointwiseDiagram D₁ (Saturated C))).Localization ⥤
        (weakEquivalences (PointwiseDiagram D₂ (Saturated C))).Localization)
      (ε : ((hasLanProperty u (Saturated C)).ι ⋙
          (weakEquivalences (PointwiseDiagram D₁ (Saturated C))).Q) ⋙ L ⟶
        colimFunctorU u ⋙ (weakEquivalences (PointwiseDiagram D₂ (Saturated C))).Q),
      L.IsRightKanExtension ε ∧
        Nonempty (L ⊣ IsCofibrantApproximation.derivedV₂ (restriction u (Saturated C))
          (weakEquivalence_restriction_map u)) :=
  homotopyColimit_exists_and_adjoint u (saturated_coproductCofibrationAxiom (C := C) h5)
    (saturated_trivialCoproductAxiom (C := C) h5 h5t)
    (fun f g h ↦ saturated_twoOutOfSix C f g h) (constantTelescopeAxiom_saturated C h5 h5t)

end ABCCofibrations
