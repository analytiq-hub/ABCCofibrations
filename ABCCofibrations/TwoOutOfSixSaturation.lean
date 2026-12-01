/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.HomotopyColimitComposition
public import ABCCofibrations.HomotopyIsomorphisms

/-! # Two out of six makes the weak equivalences saturated

In a precofibration category whose weak equivalences satisfy two out of six, a map
is a weak equivalence iff it becomes an isomorphism in the homotopy category
(`weakEquivalence_of_isIso_map`). For a map between cofibrant objects, Lemma 7.2.1
gives cofibrations `f'`, `f''` with `f f'` and `f' f''` weak equivalences, and two
out of six finishes; cofibrant replacement handles the general case.

Consequences, with CF5 and no CF6:

* T3c holds for `C` itself (`constantTelescopeAxiom_of_twoOutOfSix`);
* Theorem 9.6.3′ holds for `(C, W)` itself: homotopy colimits along every functor of
  small categories exist and are left adjoint to `ho u*`
  (`homotopyColimit_exists_and_adjoint_of_twoOutOfSix`);
* the conservation property (Theorem 9.7.1) holds, for every small `D`
  (`isIso_map_of_isIso_app`).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory TelescopedResolution RelativeColimit

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C] [HasInitial C] [ABCPrecofibrationCategory C]
  (h26 : ∀ {A B X Y : C} (f : A ⟶ B) (g : B ⟶ X) (h : X ⟶ Y),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)

include h26 in
/-- **Two out of six implies saturation.** A map inverted in the homotopy category
is a weak equivalence. -/
theorem weakEquivalence_of_isIso_map {X Y : C} (f : X ⟶ Y)
    (h : IsIso ((weakEquivalences C).Q.map f)) : WeakEquivalence f := by
  let L := (weakEquivalences C).Q
  obtain ⟨A, rX, hA, hrX⟩ := exists_cofibrant_replacement X
  obtain ⟨B, rY, hB, hrY⟩ := exists_cofibrant_replacement Y
  let := hasBinaryCoproduct A B
  have := coprod_cofibrant (A := A) (B := B)
  obtain ⟨B', i, p, hi, hp, hip⟩ := factorization (coprod.desc (rX ≫ f) rY)
  have := cofibrant_target i
  let f' : A ⟶ B' := coprod.inl ≫ i
  have hsq : f' ≫ p = rX ≫ f := by simp [f', hip]
  have := Localization.inverts L _ _ hrX.mem
  have := Localization.inverts L _ _ hp.mem
  have hf' : IsIso (L.map f') := by
    have : IsIso (L.map (f' ≫ p)) := by rw [hsq, L.map_comp]; infer_instance
    rw [L.map_comp] at this
    exact IsIso.of_isIso_comp_right (L.map f') (L.map p)
  obtain ⟨B₁, B₂, g, k, -, -, hg, hk⟩ := (isIso_map_iff L f').1 hf'
  have hk' : WeakEquivalence k := h26 f' g k hg hk
  have : WeakEquivalence g := weakEquivalence_of_postcomp g k
  have : WeakEquivalence f' := weakEquivalence_of_postcomp f' g
  have : WeakEquivalence (rX ≫ f) := by rw [← hsq]; infer_instance
  exact weakEquivalence_of_precomp rX f

include h26 in
/-- T3c for `C` itself, under two out of six and CF5. -/
theorem constantTelescopeAxiom_of_twoOutOfSix (h5 : CoproductCofibrationAxiom.{0} C)
    (h5t : TrivialCoproductAxiom.{0} C) : Zigzag.ConstantTelescopeAxiom C :=
  Zigzag.constantTelescopeAxiom_of_saturated h5 h5t (weakEquivalence_of_isIso_map h26)

include h26 in
/-- **Theorem 9.6.3′ for `(C, W)`.** Let `C` satisfy CF1–CF5 and two out of six. Then
homotopy colimits along every functor `u : D₁ ⥤ D₂` of small categories exist in the
sense of Definition 9.6.1 (a right Kan extension in mathlib's terminology) and are
left adjoint to `ho u*`. CF6 is not used. -/
theorem homotopyColimit_exists_and_adjoint_of_twoOutOfSix {D₁ D₂ : Type} [SmallCategory D₁]
    [SmallCategory D₂] (u : D₁ ⥤ D₂) (h5 : CoproductCofibrationAxiom.{0} C)
    (h5t : TrivialCoproductAxiom.{0} C) :
    ∃ (L : (weakEquivalences (PointwiseDiagram D₁ C)).Localization ⥤
        (weakEquivalences (PointwiseDiagram D₂ C)).Localization)
      (ε : ((hasLanProperty u C).ι ⋙ (weakEquivalences (PointwiseDiagram D₁ C)).Q) ⋙ L ⟶
        colimFunctorU u ⋙ (weakEquivalences (PointwiseDiagram D₂ C)).Q),
      L.IsRightKanExtension ε ∧
        Nonempty (L ⊣ IsCofibrantApproximation.derivedV₂ (restriction u C)
          (weakEquivalence_restriction_map u)) :=
  homotopyColimit_exists_and_adjoint u h5 h5t h26 (constantTelescopeAxiom_of_twoOutOfSix h26 h5 h5t)

include h26 in
/-- **Conservation (Theorem 9.7.1) under two out of six.** For any small `D`, a map of
`D`-diagrams whose components are isomorphisms in `ho C` is an isomorphism in the
homotopy category of `D`-diagrams. -/
theorem isIso_map_of_isIso_app {D : Type} [SmallCategory D] {A B : PointwiseDiagram D C}
    (f : A ⟶ B) (h : ∀ d, IsIso ((weakEquivalences C).Q.map (NatTrans.app f d))) :
    IsIso ((weakEquivalences (PointwiseDiagram D C)).Q.map f) :=
  MorphismProperty.Q_inverts _ f fun d ↦ weakEquivalence_of_isIso_map h26 _ (h d)

end ABCCofibrations
