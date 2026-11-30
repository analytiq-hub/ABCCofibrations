/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ZigzagDiagrams

/-! # Telescope maps do not depend on the presentation

Let `f : G ⟶ G'` be a map of zigzag diagrams. A *lift* of `f` is a map
`φ : P ⟶ Q` of Reedy cofibrant zigzag diagrams with levelwise weak equivalences
`r : P ⟶ G`, `s : Q ⟶ G'` and `φ ≫ s = r ≫ f`. We show that whether the map of
telescopes `colim φ` is a weak equivalence does not depend on the lift
(`Lift.weakEquivalence_colimMap_iff`). Only CF1–CF4 and CF5 are used.

This is the choice-independence step (T0) behind the shift lemma of
`docs/mathematics/homotopy-colimits-without-cf6.md` (§3, T2): to show that
every lift of a given map induces a weak equivalence of telescopes, it suffices
to exhibit one.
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

/-- Reedy cofibrations of zigzag diagrams are pointwise cofibrations, using CF5(1). -/
theorem reedyCofibrationsArePointwise (h5 : CoproductCofibrationAxiom.{0} M) :
    ReedyCofibrationsArePointwise Zigzag M :=
  reedyCofibrationsArePointwise_bounded h5 2 deg (fun f ↦ deg_cond f) deg_lt_two

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
theorem colimMap_comp' {F G H : Zigzag ⥤ M} [HasColimit F] [HasColimit G] [HasColimit H]
    (α : F ⟶ G) (β : G ⟶ H) : colimMap (α ≫ β) = colimMap α ≫ colimMap β := by
  apply colimit.hom_ext
  intro j
  simp

/-- Reedy factorization of zigzag diagrams, using CF5(1). -/
theorem reedy_factorization (h5 : CoproductCofibrationAxiom.{0} M) {X Y : Zigzag ⥤ M}
    [∀ d, HasColimit (latchingDiagram X d)] (hX : IsReedyCofibrant X) (f : X ⟶ Y) :
    ∃ (Z : Zigzag ⥤ M) (_ : ∀ d, HasColimit (latchingDiagram Z d)) (i : X ⟶ Z) (p : Z ⟶ Y),
      IsReedyCofibration i ∧ (∀ d, WeakEquivalence (p.app d)) ∧ i ≫ p = f :=
  reedy_factorization_bounded h5 2 Zigzag deg (fun g ↦ deg_cond g) deg_lt_two X Y hX f

theorem weakEquivalence_app_of_fac {X Y Z : Zigzag ⥤ M} {u : X ⟶ Y} {w : Y ⟶ Z} {s : X ⟶ Z}
    (fac : u ≫ w = s) (hw : ∀ d, WeakEquivalence (w.app d)) (hs : ∀ d, WeakEquivalence (s.app d))
    (d : Zigzag) : WeakEquivalence (u.app d) := by
  have := hw d
  have := hs d
  exact weakEquivalence_of_postcomp_of_fac (by rw [← NatTrans.comp_app, fac])

variable (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)
include h5 h5t

/-- Two Reedy cofibrations out of the same diagram, into presentations of the
same target, induce telescope maps that are weak equivalences together. -/
theorem weakEquivalence_colimMap_iff_of_reedyCofibration {P Q₁ Q₂ G : Zigzag ⥤ M}
    [∀ d, HasColimit (latchingDiagram P d)] [∀ d, HasColimit (latchingDiagram Q₁ d)]
    [∀ d, HasColimit (latchingDiagram Q₂ d)] [HasColimit P] [HasColimit Q₁] [HasColimit Q₂]
    (i₁ : P ⟶ Q₁) (i₂ : P ⟶ Q₂) (hi₁ : IsReedyCofibration i₁) (hi₂ : IsReedyCofibration i₂)
    (s₁ : Q₁ ⟶ G) (s₂ : Q₂ ⟶ G) (hs₁ : ∀ d, WeakEquivalence (s₁.app d))
    (hs₂ : ∀ d, WeakEquivalence (s₂.app d)) (h : i₁ ≫ s₁ = i₂ ≫ s₂) :
    WeakEquivalence (colimMap i₁) ↔ WeakEquivalence (colimMap i₂) := by
  have hcof : ReedyCofibrationsArePointwise Zigzag M := reedyCofibrationsArePointwise h5
  have : HasPushout i₁ i₂ :=
    hasPushout_of_pointwise i₁ i₂ (hasPushout_app_of hcof i₂ hi₁ hi₂.2.1)
  obtain ⟨_, hinr⟩ := IsReedyCofibration.isPushout_of (A := P) (B := Q₁) (C := Q₂) hcof
    (IsPushout.of_hasPushout i₁ i₂) hi₁ hi₂.2.1
  obtain ⟨R, _, j, w, hj, hw, hjw⟩ := reedy_factorization h5 hinr.2.1 (pushout.desc s₁ s₂ h)
  obtain ⟨_, -⟩ := exists_colimit h5 R hj.2.1
  have hu₁ := weakEquivalence_app_of_fac (u := pushout.inl i₁ i₂ ≫ j) (w := w) (s := s₁)
    (by rw [Category.assoc, hjw, pushout.inl_desc]) hw hs₁
  have hu₂ := weakEquivalence_app_of_fac (u := pushout.inr i₁ i₂ ≫ j) (w := w) (s := s₂)
    (by rw [Category.assoc, hjw, pushout.inr_desc]) hw hs₂
  obtain ⟨_, _, h₁⟩ := weakEquivalence_colimMap h5 h5t (pushout.inl i₁ i₂ ≫ j) hi₁.2.1 hj.2.1 hu₁
  obtain ⟨_, _, h₂⟩ := weakEquivalence_colimMap h5 h5t (pushout.inr i₁ i₂ ≫ j) hi₂.2.1 hj.2.1 hu₂
  have hsq : colimMap i₁ ≫ colimMap (pushout.inl i₁ i₂ ≫ j) =
      colimMap i₂ ≫ colimMap (pushout.inr i₁ i₂ ≫ j) := by
    rw [← colimMap_comp', ← colimMap_comp', pushout.condition_assoc]
  rw [← weakEquivalence_postcomp_iff (colimMap i₁) (colimMap (pushout.inl i₁ i₂ ≫ j)), hsq,
    weakEquivalence_postcomp_iff]

/-- Two maps out of the same Reedy cofibrant diagram, into presentations of the
same target, induce telescope maps that are weak equivalences together. -/
theorem weakEquivalence_colimMap_iff_of_sameSource {P Q₁ Q₂ G : Zigzag ⥤ M}
    [∀ d, HasColimit (latchingDiagram P d)] [∀ d, HasColimit (latchingDiagram Q₁ d)]
    [∀ d, HasColimit (latchingDiagram Q₂ d)] [HasColimit P] [HasColimit Q₁] [HasColimit Q₂]
    (hP : IsReedyCofibrant P) (hQ₁ : IsReedyCofibrant Q₁) (hQ₂ : IsReedyCofibrant Q₂)
    (φ₁ : P ⟶ Q₁) (φ₂ : P ⟶ Q₂) (s₁ : Q₁ ⟶ G) (s₂ : Q₂ ⟶ G)
    (hs₁ : ∀ d, WeakEquivalence (s₁.app d)) (hs₂ : ∀ d, WeakEquivalence (s₂.app d))
    (h : φ₁ ≫ s₁ = φ₂ ≫ s₂) :
    WeakEquivalence (colimMap φ₁) ↔ WeakEquivalence (colimMap φ₂) := by
  obtain ⟨Q₁', _, i₁, w₁, hi₁, hw₁, hf₁⟩ := reedy_factorization h5 hP φ₁
  obtain ⟨Q₂', _, i₂, w₂, hi₂, hw₂, hf₂⟩ := reedy_factorization h5 hP φ₂
  obtain ⟨_, -⟩ := exists_colimit h5 Q₁' hi₁.2.1
  obtain ⟨_, -⟩ := exists_colimit h5 Q₂' hi₂.2.1
  obtain ⟨_, _, hW₁⟩ := weakEquivalence_colimMap h5 h5t w₁ hi₁.2.1 hQ₁ hw₁
  obtain ⟨_, _, hW₂⟩ := weakEquivalence_colimMap h5 h5t w₂ hi₂.2.1 hQ₂ hw₂
  have hs₁' (d : Zigzag) : WeakEquivalence ((w₁ ≫ s₁).app d) := by
    have := hw₁ d
    have := hs₁ d
    rw [NatTrans.comp_app]
    infer_instance
  have hs₂' (d : Zigzag) : WeakEquivalence ((w₂ ≫ s₂).app d) := by
    have := hw₂ d
    have := hs₂ d
    rw [NatTrans.comp_app]
    infer_instance
  have key := weakEquivalence_colimMap_iff_of_reedyCofibration h5 h5t i₁ i₂ hi₁ hi₂ _ _ hs₁' hs₂'
    (by rw [← Category.assoc, hf₁, ← Category.assoc, hf₂, h])
  rw [← hf₁, ← hf₂, colimMap_comp', colimMap_comp', weakEquivalence_postcomp_iff,
    weakEquivalence_postcomp_iff]
  exact key

omit h5t in
/-- Two Reedy cofibrant presentations of the same zigzag diagram admit a common
refinement: a third presentation receiving levelwise weak equivalences from both,
compatibly with the maps to the diagram. Only CF5(1) is used. -/
theorem exists_common_presentation {P₁ P₂ G : Zigzag ⥤ M}
    [∀ d, HasColimit (latchingDiagram P₁ d)] [∀ d, HasColimit (latchingDiagram P₂ d)]
    (h₁ : IsReedyCofibrant P₁) (h₂ : IsReedyCofibrant P₂) (r₁ : P₁ ⟶ G) (r₂ : P₂ ⟶ G)
    (hr₁ : ∀ d, WeakEquivalence (r₁.app d)) (hr₂ : ∀ d, WeakEquivalence (r₂.app d)) :
    ∃ (S : Zigzag ⥤ M) (_ : ∀ d, HasColimit (latchingDiagram S d)) (t : S ⟶ G)
      (a₁ : P₁ ⟶ S) (a₂ : P₂ ⟶ S), IsReedyCofibrant S ∧ (∀ d, WeakEquivalence (t.app d)) ∧
        (∀ d, WeakEquivalence (a₁.app d)) ∧ (∀ d, WeakEquivalence (a₂.app d)) ∧
        a₁ ≫ t = r₁ ∧ a₂ ≫ t = r₂ := by
  have hcof : ReedyCofibrationsArePointwise Zigzag M := reedyCofibrationsArePointwise h5
  let ι₁ : (⊥_ (ReedyDiagram Zigzag M) : Zigzag ⥤ M) ⟶ P₁ :=
    initial.to (P₁ : ReedyDiagram Zigzag M)
  let ι₂ : (⊥_ (ReedyDiagram Zigzag M) : Zigzag ⥤ M) ⟶ P₂ :=
    initial.to (P₂ : ReedyDiagram Zigzag M)
  obtain ⟨_, _, hι₁⟩ := (ReedyDiagram.cofibration_iff _).1
    (ReedyDiagram.isCofibrant_of_isReedyCofibrant (X := (P₁ : ReedyDiagram Zigzag M)) h₁)
  have : HasPushout ι₁ ι₂ := hasPushout_of_pointwise ι₁ ι₂ (hasPushout_app_of hcof ι₂ hι₁ h₂)
  obtain ⟨_, hinr⟩ := IsReedyCofibration.isPushout_of (B := P₁) (C := P₂) hcof
    (IsPushout.of_hasPushout ι₁ ι₂) hι₁ h₂
  have hcond : ι₁ ≫ r₁ = ι₂ ≫ r₂ := by ext
  obtain ⟨S, _, j, t, hj, ht, hjt⟩ := reedy_factorization h5 hinr.2.1 (pushout.desc r₁ r₂ hcond)
  have e₁ : (pushout.inl ι₁ ι₂ ≫ j) ≫ t = r₁ := by rw [Category.assoc, hjt, pushout.inl_desc]
  have e₂ : (pushout.inr ι₁ ι₂ ≫ j) ≫ t = r₂ := by rw [Category.assoc, hjt, pushout.inr_desc]
  exact ⟨S, inferInstance, t, _, _, hj.2.1, ht, weakEquivalence_app_of_fac e₁ ht hr₁,
    weakEquivalence_app_of_fac e₂ ht hr₂, e₁, e₂⟩

omit h5 h5t in
variable (M) in
/-- A lift of `f : G ⟶ G'` to a map of Reedy cofibrant zigzag diagrams, over
levelwise weak equivalences. -/
structure Lift {G G' : Zigzag ⥤ M} (f : G ⟶ G') where
  /-- The source presentation. -/
  P : Zigzag ⥤ M
  /-- The target presentation. -/
  Q : Zigzag ⥤ M
  [latchingP : ∀ d, HasColimit (latchingDiagram P d)]
  [latchingQ : ∀ d, HasColimit (latchingDiagram Q d)]
  reedyP : IsReedyCofibrant P
  reedyQ : IsReedyCofibrant Q
  /-- The weak equivalence to the source. -/
  r : P ⟶ G
  /-- The weak equivalence to the target. -/
  s : Q ⟶ G'
  weq_r : ∀ d, WeakEquivalence (r.app d)
  weq_s : ∀ d, WeakEquivalence (s.app d)
  /-- The lifted map. -/
  φ : P ⟶ Q
  comm : φ ≫ s = r ≫ f

attribute [instance] Lift.latchingP Lift.latchingQ

/-- **Choice independence (T0).** For two lifts of the same map of zigzag
diagrams, the induced maps of telescopes are weak equivalences together. -/
theorem Lift.weakEquivalence_colimMap_iff {G G' : Zigzag ⥤ M} {f : G ⟶ G'}
    (L₁ L₂ : Lift M f) [HasColimit L₁.P] [HasColimit L₁.Q] [HasColimit L₂.P] [HasColimit L₂.Q] :
    WeakEquivalence (colimMap L₁.φ) ↔ WeakEquivalence (colimMap L₂.φ) := by
  -- A common source presentation `S`, receiving weak equivalences from `L₁.P` and `L₂.P`.
  obtain ⟨S, _, t, a₁, a₂, hS, ht, -, -, e₁, e₂⟩ :=
    exists_common_presentation h5 L₁.reedyP L₂.reedyP L₁.r L₂.r L₁.weq_r L₂.weq_r
  obtain ⟨_, -⟩ := exists_colimit h5 S hS
  -- A presentation `U` of `G'` with a lift `k : S ⟶ U` of `f`.
  obtain ⟨U, _, k, v, hk, hv, hkv⟩ := reedy_factorization h5 hS (t ≫ f)
  obtain ⟨_, -⟩ := exists_colimit h5 U hk.2.1
  have key (L : Lift M f) [HasColimit L.P] [HasColimit L.Q] (a : L.P ⟶ S) (hat : a ≫ t = L.r) :
      WeakEquivalence (colimMap L.φ) ↔ WeakEquivalence (colimMap k) := by
    have ha := weakEquivalence_app_of_fac hat ht L.weq_r
    obtain ⟨_, _, hA⟩ := weakEquivalence_colimMap h5 h5t a L.reedyP hS ha
    rw [weakEquivalence_colimMap_iff_of_sameSource h5 h5t L.reedyP L.reedyQ hk.2.1 L.φ (a ≫ k)
      L.s v L.weq_s hv (by rw [L.comm, Category.assoc, hkv, ← Category.assoc, hat]),
      colimMap_comp', weakEquivalence_precomp_iff]
  rw [key L₁ a₁ e₁, key L₂ a₂ e₂]

end Zigzag

end ABCCofibrations
