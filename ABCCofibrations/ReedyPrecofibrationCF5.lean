/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ContractionSequences
public import ABCCofibrations.SmallDiagramPrecategory

/-! # The Reedy precofibration structure from CF5

Theorem 9.2.4(1)(a), CF1–CF4, for an arbitrary small direct category `D` and a
precofibration category `M` satisfying CF5(1) (`CoproductCofibrationAxiom`).
`SmallDiagramPrecategory.lean` assumes the full CF1–CF6 class. Here Reedy
cofibrations are pointwise by `reedyCofibrationsArePointwise_of_deg`, which uses
only CF5(1): the latching categories of `D` have degree bounded by the degree of
their object. CF6 is not used.

Because the extra hypothesis is not a class, the structure is a theorem
(`ReedyDiagram.precofibrationCategory_of_coproductCofibrationAxiom`), to be
installed locally.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

namespace ReedyDiagram

variable {D : Type w} [SmallCategory D] [IsDirect D]
  {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

/-- Reedy cofibrations over a small direct category are pointwise, from CF5(1). -/
theorem reedyCofibrationsArePointwise_of_isDirect (h5 : CoproductCofibrationAxiom.{w} M) :
    ReedyCofibrationsArePointwise D M := by
  obtain ⟨deg, hdeg⟩ := IsDirect.exists_deg (D := D)
  exact reedyCofibrationsArePointwise_of_deg h5 deg hdeg

/-- **Theorem 9.2.4(1)(a)**, CF1–CF4, from CF5(1) alone: the diagrams over a small
direct `D`, with pointwise weak equivalences and Reedy cofibrations, form a
precofibration category. CF6 is not used. -/
theorem precofibrationCategory_of_coproductCofibrationAxiom
    (h5 : CoproductCofibrationAxiom.{w} M) :
    ABCPrecofibrationCategory (ReedyDiagram D M) := by
  have hcof : ReedyCofibrationsArePointwise D M := reedyCofibrationsArePointwise_of_isDirect h5
  exact
  { initial_cofibrant := isCofibrant_of_isReedyCofibrant (X := ⊥_ (ReedyDiagram D M))
      isReedyCofibrant_initial
    cofibrations_comp := ⟨fun {X Y Z} f g hf hg ↦ by
      obtain ⟨hX, _, hf⟩ := hf
      obtain ⟨_, hZ, hg⟩ := hg
      exact ⟨hX, hZ, IsReedyCofibration.comp hf hg⟩⟩
    weakEquivalence_of_isIso := fun {X Y} f hf ↦ ⟨fun e ↦ by
      have : @IsIso (D ⥤ M) _ X Y f := hf
      have : IsIso (NatTrans.app f e) := NatIso.isIso_app_of_isIso f e
      exact weakEquivalence_of_isIso _⟩
    cofibration_of_isIso := fun {X Y} f hf hA ↦ by
      obtain ⟨_, hA⟩ := isReedyCofibrant_of_isCofibrant hA
      have : @IsIso (D ⥤ M) _ X Y f := hf
      obtain ⟨_, h⟩ := isReedyCofibration_of_isIso (D := D) (M := M) (X := X) (Y := Y) f hA
      exact ⟨⟨inferInstance, inferInstance, h⟩⟩
    weakEquivalences_twoOutOfThree := inferInstance
    hasPushout := fun {A B C} i f hA hC hi ↦ by
      obtain ⟨_, _, hi⟩ := (cofibration_iff i).1 hi
      obtain ⟨_, hC⟩ := isReedyCofibrant_of_isCofibrant hC
      exact hasPushout_of_pointwise i f (hasPushout_app_of hcof f hi hC)
    cofibration_of_isPushout := fun {A B C E i f g j} h hA hC hi ↦ by
      obtain ⟨_, _, hi⟩ := (cofibration_iff i).1 hi
      obtain ⟨_, hC⟩ := isReedyCofibrant_of_isCofibrant hC
      obtain ⟨_, hj⟩ := IsReedyCofibration.isPushout_of hcof h hi hC
      exact ⟨⟨inferInstance, inferInstance, hj⟩⟩
    weakEquivalence_of_isPushout := fun {A B C E i f g j} h hA hC hi hw ↦ by
      obtain ⟨_, _, hi⟩ := (cofibration_iff i).1 hi
      obtain ⟨_, hC⟩ := isReedyCofibrant_of_isCofibrant hC
      refine ⟨fun e ↦ ?_⟩
      have hT := isPushout_app h (hasPushout_app_of hcof f hi hC) e
      have := hi.1.isCofibrant_obj e
      have := hC.isCofibrant_obj e
      have := (hcof hi e).2
      have : WeakEquivalence (NatTrans.app i e) := (weakEquivalence_iff i).1 hw e
      exact weakEquivalence_of_isPushout hT
    factorization := fun {A B} f hA ↦ by
      obtain ⟨_, hA⟩ := isReedyCofibrant_of_isCofibrant hA
      obtain ⟨Y', _, f', r, hf', hr, hfr⟩ := reedy_factorization_small h5 hA f
      exact ⟨Y', f', r, ⟨⟨inferInstance, inferInstance, hf'⟩⟩, ⟨hr⟩, hfr⟩ }

end ReedyDiagram

end ABCCofibrations
