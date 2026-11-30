/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ZigzagChoice

/-! # Telescopes of homotopically constant zigzags

The constant telescope lemma (T3c, `ConstantTelescopeAxiom`) concerns only
presentations of constant diagrams. Here we deduce the general statement (T3):
for a Reedy cofibrant zigzag `P` all of whose arrows are weak equivalences,
`P (a 0) ⟶ colim P` is a weak equivalence
(`weakEquivalence_colimit_ι_of_homotopicallyConstant`). CF6 is not used.

The finite telescopes `Cₙ` of `P` (`Zigzag.stage`, built by pushouts) form a
strict sequence of trivial cofibrations, presented by `P`. The structure maps
`C₀ ⟶ Cₙ` form a levelwise weak equivalence from the constant diagram at `C₀`.
A presentation of that constant diagram has a trivial telescope by T3c, and a
common refinement of the two presentations (`exists_common_presentation`)
transfers this to `P`.

This is step 2 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Zigzag

open ABCPrecofibrationCategory

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

section Stages

variable (P : Zigzag ⥤ M) (hA : ∀ n, IsCofibrant (P.obj (a n)))
  (hi : ∀ n, Cofibration (P.map (homOfLE (a_le_b n))))

theorem proj_stages_map_left (n : ℕ) :
    (proj ⋙ stages P hA hi).map (homOfLE (a_le_b n)) = stageMap P hA hi n := by
  change (stages P hA hi).map (succHom n) = _
  exact stages_map_succ P hA hi n

theorem proj_stages_map_right (n : ℕ) :
    (proj ⋙ stages P hA hi).map (homOfLE (a_succ_le_b n)) = 𝟙 _ := by
  change (stages P hA hi).map (𝟙 (n + 1)) = _
  exact (stages P hA hi).map_id _

/-- `P` presents the sequence of its finite telescopes. -/
noncomputable def toStages : P ⟶ proj ⋙ stages P hA hi :=
  homMk (F := P) (G := proj ⋙ stages P hA hi) (fun n ↦ (stage P hA hi n).j)
    (fun n ↦ stageInl P hA hi n)
    (fun n ↦ by rw [proj_stages_map_left]; exact stage_condition P hA hi n)
    (fun n ↦ by rw [proj_stages_map_right, Category.comp_id]; exact (stage_succ_j P hA hi n).symm)

variable (hl : ∀ n, WeakEquivalence (P.map (homOfLE (a_le_b n))))
  (hr : ∀ n, WeakEquivalence (P.map (homOfLE (a_succ_le_b n))))
include hl hr

theorem weakEquivalence_stage_j (n : ℕ) :
    WeakEquivalence (stage P hA hi n).j ∧ WeakEquivalence (stageInl P hA hi n) := by
  have hw := weakEquivalence_stageMap P hA hi hl
  induction n with
  | zero =>
    have hj : WeakEquivalence (stage P hA hi 0).j := weakEquivalence_of_isIso (𝟙 _)
    refine ⟨hj, ?_⟩
    have := hl 0
    have := hw 0
    exact weakEquivalence_of_precomp_of_fac (stage_condition P hA hi 0)
  | succ n ih =>
    obtain ⟨hj, hinl⟩ := ih
    have hj' : WeakEquivalence (stage P hA hi (n + 1)).j := by
      rw [stage_succ_j]
      have := hr n
      infer_instance
    refine ⟨hj', ?_⟩
    have := hl (n + 1)
    have := hw (n + 1)
    exact weakEquivalence_of_precomp_of_fac (stage_condition P hA hi (n + 1))

theorem weakEquivalence_toStages (x : Zigzag) :
    WeakEquivalence ((toStages P hA hi).app x) := by
  cases x with
  | a n => exact (weakEquivalence_stage_j P hA hi hl hr n).1
  | b n => exact (weakEquivalence_stage_j P hA hi hl hr n).2

omit hr in
theorem weakEquivalence_stages_map_zero (n : ℕ) :
    WeakEquivalence ((stages P hA hi).map (homOfLE (Nat.zero_le n))) := by
  induction n with
  | zero =>
    rw [show (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0) = 𝟙 0 from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id]
    exact weakEquivalence_of_isIso _
  | succ n ih =>
    rw [show (homOfLE (Nat.zero_le (n + 1)) : (0 : ℕ) ⟶ n + 1) =
        homOfLE (Nat.zero_le n) ≫ succHom n from Subsingleton.elim _ _, Functor.map_comp,
      stages_map_succ]
    have := weakEquivalence_stageMap P hA hi hl n
    infer_instance

end Stages

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
/-- The structure maps out of the first object, as a map from a constant zigzag. -/
noncomputable def fromFirst (Y : ℕ ⥤ M) : (Functor.const Zigzag).obj (Y.obj 0) ⟶ proj ⋙ Y where
  app z := Y.map (homOfLE (Nat.zero_le (proj.obj z)))
  naturality {z z'} g := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Functor.comp_map,
      ← Y.map_comp]
    rfl

/-- **T3c ⇒ T3.** If the constant telescope lemma holds, then for a Reedy cofibrant
zigzag all of whose arrows are weak equivalences, `P (a 0) ⟶ colim P` is a weak
equivalence. Only CF5 is used beyond CF1–CF4. -/
theorem weakEquivalence_colimit_ι_of_homotopicallyConstant (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M) (hT : ConstantTelescopeAxiom M)
    (P : Zigzag ⥤ M) [∀ d, HasColimit (latchingDiagram P d)] (hP : IsReedyCofibrant P)
    (hl : ∀ n, WeakEquivalence (P.map (homOfLE (a_le_b n))))
    (hr : ∀ n, WeakEquivalence (P.map (homOfLE (a_succ_le_b n)))) [HasColimit P] :
    WeakEquivalence (colimit.ι P (a 0)) := by
  have hA (n : ℕ) : IsCofibrant (P.obj (a n)) := hP.isCofibrant_obj (a n)
  have hi (n : ℕ) := cofibration_map_a_le_b P hP n
  let C := stages P hA hi
  let r := toStages P hA hi
  have hrw := weakEquivalence_toStages P hA hi hl hr
  let f := fromFirst C
  have hf (z : Zigzag) : WeakEquivalence (f.app z) :=
    weakEquivalence_stages_map_zero P hA hi hl _
  -- A presentation of the constant diagram, and its image presenting `C`.
  obtain ⟨Pc, _, rc, hPc, hrc⟩ := exists_reedyReplacement h5 ((Functor.const Zigzag).obj (C.obj 0))
  obtain ⟨P₂, _, φ, s₂, hφ, hs₂, hfac⟩ := reedy_factorization h5 hPc (rc ≫ f)
  have hφw : ∀ x, WeakEquivalence (φ.app x) := weakEquivalence_app_of_fac hfac hs₂ (fun x ↦ by
    have := hrc x
    have := hf x
    rw [NatTrans.comp_app]
    infer_instance)
  -- A common refinement of the presentations `P` and `P₂` of `C`.
  obtain ⟨S, _, t, a₁, a₂, hS, ht, ha₁, ha₂, -, -⟩ :=
    exists_common_presentation h5 hP hφ.2.1 r s₂ hrw hs₂
  obtain ⟨_, _, hca₁⟩ := weakEquivalence_colimMap h5 h5t a₁ hP hS ha₁
  obtain ⟨_, _, hcφa₂⟩ := weakEquivalence_colimMap h5 h5t (φ ≫ a₂) hPc hS (fun x ↦ by
    have := hφw x
    have := ha₂ x
    rw [NatTrans.comp_app]
    infer_instance)
  -- T3c for the constant presentation.
  have hTc := hT (C.obj 0) Pc rc hPc hrc
  have hιc : WeakEquivalence (colimit.ι Pc (a 0)) := by
    have := hrc (a 0)
    exact weakEquivalence_of_postcomp_of_fac
      (colimit.ι_desc (⟨C.obj 0, rc⟩ : Cocone Pc) (a 0))
  -- Transfer to the common refinement, then to `P`.
  have hιS : WeakEquivalence (colimit.ι S (a 0)) := by
    have := hφw (a 0)
    have := ha₂ (a 0)
    have : WeakEquivalence ((φ ≫ a₂).app (a 0)) := by rw [NatTrans.comp_app]; infer_instance
    exact weakEquivalence_of_precomp_of_fac (ι_colimMap (φ ≫ a₂) (a 0)).symm
  have := ha₁ (a 0)
  have : WeakEquivalence (colimit.ι P (a 0) ≫ colimMap a₁) := by
    rw [ι_colimMap]
    infer_instance
  exact weakEquivalence_of_postcomp _ (colimMap a₁)

end Zigzag

end ABCCofibrations
