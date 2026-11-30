/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ReedySmallStructure
public import ABCCofibrations.ReedyBoundedMaps

/-! # Reedy cofibrations are pointwise for bounded degree

Corollary 9.3.6(1) for direct categories of bounded degree, using CF5(1) but not
CF6. With `IsReedyCofibration.isPushout_of`, this gives the Reedy pushout axiom
CF3 for bounded-degree diagrams without CF6.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

/-- **Corollary 9.3.6(1)**, bounded degree: a Reedy cofibration induces
cofibrations of latching objects and of values. Only CF5(1) is used beyond
CF1–CF4. -/
theorem reedyCofibrationsArePointwise_bounded (h5 : CoproductCofibrationAxiom.{w} M) (N : ℕ)
    {D : Type w} [SmallCategory D] (deg : D → ℕ)
    (hdeg : ∀ {a b : D} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ d, deg d < N) : ReedyCofibrationsArePointwise D M := by
  intro X Y _ _ f hf d
  obtain ⟨hXL, hYL, hfL⟩ := isReedyCofibration_latching deg hdeg hf (d := d)
  obtain ⟨_, _, hL⟩ := reedyCofibration_colimMap_bounded h5 N (LatchingCategory d)
    (fun j ↦ deg j.obj.left) (fun g ↦ hdeg_latching deg hdeg d g) (fun _ ↦ hbound _) _ _ _ hfL
  have hL' : Cofibration (latchingObjMap f d) := hL
  refine ⟨hL', ?_⟩
  obtain ⟨hLX, hiX⟩ := hf.1 d
  obtain ⟨hLY, -⟩ := hf.2.1 d
  obtain ⟨P, l, r, c, hP, hl, hr, hc⟩ := hf.2.2 d
  have : IsCofibrant (X.obj d) := cofibrant_target (latchingMap X d)
  have : Cofibration l := cofibration_of_isPushout hP.flip
  rw [← hl]
  infer_instance

end ABCCofibrations
