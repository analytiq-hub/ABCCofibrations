/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.LocalSmallness
public import ABCCofibrations.SmallSums

/-! # Extension up to weak equivalence, and gluing countably many targets

Two lemmas used in the proof of the constant telescope lemma
(`docs/mathematics/homotopy-colimits-without-cf6.md`, §6A).

* **Lemma E** (`exists_extension_of_map_fac`). Let `j : X ↣ Y` be a cofibration of
  cofibrant objects and `k : X ⟶ B` with `B` cofibrant. If `L k` factors through
  `L j` in a localization `L`, then after a trivial cofibration `t : B ↣ B'` the map
  `t ∘ k` extends strictly along `j`. The proof represents the factorization by a
  fraction with trivial-cofibration denominator, turns the resulting equality in
  the localization into a left homotopy, and extends the homotopy along `j` by
  gluing the far copy of `Y` and factoring. Only CF1–CF4 are used.
* **Countable gluing** (`exists_common_target`). Countably many weak equivalences
  out of a cofibrant object that are cofibrations factor through one weak
  equivalence, by a single pushout along a coproduct. This uses CF5.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C] [HasInitial C] [ABCPrecofibrationCategory C]

/-- **Lemma E (extension up to weak equivalence).** Let `j : X ⟶ Y` be a cofibration
of cofibrant objects, `B` cofibrant and `k : X ⟶ B`. If `L j ≫ φ = L k` for some
`φ : L Y ⟶ L B` in a localization `L`, then there are a trivial cofibration
`t : B ⟶ B'` and `k' : Y ⟶ B'` with `j ≫ k' = k ≫ t`. -/
theorem exists_extension_of_map_fac {D : Type*} [Category D] (L : C ⥤ D)
    [L.IsLocalization (weakEquivalences C)] {X Y B : C} [IsCofibrant X] [IsCofibrant Y]
    [IsCofibrant B] (j : X ⟶ Y) [Cofibration j] (k : X ⟶ B) (φ : L.obj Y ⟶ L.obj B)
    (hφ : L.map j ≫ φ = L.map k) :
    ∃ (B' : C) (t : B ⟶ B') (k' : Y ⟶ B'), Cofibration t ∧ WeakEquivalence t ∧
      j ≫ k' = k ≫ t := by
  obtain ⟨Z, f, s, hZ, hs, hsw, h⟩ := exists_ambient_trivialCofibration_fraction L φ
  have e : L.map (j ≫ f) = L.map (k ≫ s) := by
    rw [L.map_comp, ← h, ← Category.assoc, hφ, L.map_comp]
  let := hasBinaryCoproduct X X
  obtain ⟨Z', b, hb, hbw, P, hP, ⟨H⟩⟩ := (map_eq_iff_leftHomotopy L (j ≫ f) (k ≫ s)).1 e
  have := cofibrant_target b
  have := hP
  have := cylinder_cofibrant P
  have := cofibration_cylinder_i₀ P
  have := weakEquivalence_cylinder_i₀ P
  -- Glue `Y` to the `i₀`-end of the cylinder.
  let sqW := IsPushout.of_hasPushout P.i₀ j
  let W := pushout P.i₀ j
  have : IsCofibrant W := by
    have := cofibration_of_isPushout sqW
    exact cofibrant_target (pushout.inr P.i₀ j)
  have hY₀ : WeakEquivalence (pushout.inr P.i₀ j) := weakEquivalence_of_isPushout sqW
  -- Glue the far copy of `Y` to the `i₁`-end.
  let sqR := IsPushout.of_hasPushout j (P.i₁ ≫ pushout.inl P.i₀ j)
  let R := pushout j (P.i₁ ≫ pushout.inl P.i₀ j)
  have hWR : Cofibration (pushout.inr j (P.i₁ ≫ pushout.inl P.i₀ j)) :=
    cofibration_of_isPushout sqR
  have : IsCofibrant R := cofibrant_target (pushout.inr j (P.i₁ ≫ pushout.inl P.i₀ j))
  -- The retraction of `R` onto `Y`, factored.
  let ρW : W ⟶ Y := pushout.desc (P.π ≫ j) (𝟙 Y) (by simp)
  let ρ : R ⟶ Y := pushout.desc (𝟙 Y) ρW (by simp [ρW])
  obtain ⟨V, v, πV, hv, hπV, hvπ⟩ := factorization ρ
  let w : W ⟶ V := pushout.inr j (P.i₁ ≫ pushout.inl P.i₀ j) ≫ v
  have hw : Cofibration w := inferInstance
  have hi₀ : pushout.inr P.i₀ j ≫ w ≫ πV = 𝟙 Y := by
    simp only [w, Category.assoc, hvπ, ρ, pushout.inr_desc, ρW]
  have hw' : WeakEquivalence w := by
    have : WeakEquivalence (pushout.inr P.i₀ j ≫ w) := by
      have : WeakEquivalence ((pushout.inr P.i₀ j ≫ w) ≫ πV) := by
        rw [Category.assoc, hi₀]
        exact weakEquivalence_of_isIso _
      exact weakEquivalence_of_postcomp _ πV
    exact weakEquivalence_of_precomp (pushout.inr P.i₀ j) w
  -- Push the target out along `w`.
  let d : W ⟶ Z' := pushout.desc H.h (f ≫ b) (by rw [H.h₀, Category.assoc])
  let sqB := IsPushout.of_hasPushout w d
  have hinr : Cofibration (pushout.inr w d) := cofibration_of_isPushout sqB
  have hinrw : WeakEquivalence (pushout.inr w d) := weakEquivalence_of_isPushout sqB
  refine ⟨pushout w d, s ≫ b ≫ pushout.inr w d,
    pushout.inl j (P.i₁ ≫ pushout.inl P.i₀ j) ≫ v ≫ pushout.inl w d, inferInstance,
    inferInstance, ?_⟩
  have hc := pushout.condition (f := j) (g := P.i₁ ≫ pushout.inl P.i₀ j)
  calc j ≫ pushout.inl j (P.i₁ ≫ pushout.inl P.i₀ j) ≫ v ≫ pushout.inl w d
      = P.i₁ ≫ pushout.inl P.i₀ j ≫ w ≫ pushout.inl w d := by
        rw [← Category.assoc j, hc]
        simp [w]
    _ = P.i₁ ≫ pushout.inl P.i₀ j ≫ d ≫ pushout.inr w d := by rw [pushout.condition]
    _ = k ≫ s ≫ b ≫ pushout.inr w d := by
        rw [← Category.assoc (pushout.inl P.i₀ j), pushout.inl_desc, ← Category.assoc, H.h₁]
        simp

/-- **Countable gluing of targets (CF5).** Weak equivalences `t n : B ⟶ B' n` that
are cofibrations, out of a cofibrant `B`, all factor through a single weak
equivalence `t : B ⟶ B''`. -/
theorem exists_common_target (h5 : CoproductCofibrationAxiom.{0} C)
    (h5t : TrivialCoproductAxiom.{0} C) {B : C} [IsCofibrant B] {B' : ℕ → C}
    (t : ∀ n, B ⟶ B' n) [∀ n, Cofibration (t n)] [∀ n, WeakEquivalence (t n)] :
    ∃ (B'' : C) (s : B ⟶ B'') (u : ∀ n, B' n ⟶ B''), WeakEquivalence s ∧
      ∀ n, t n ≫ u n = s := by
  have hB' (n : ℕ) : IsCofibrant (B' n) := cofibrant_target (t n)
  have := h5.hasCoproduct (fun _ : ℕ ↦ B) (fun _ ↦ inferInstance)
  have := h5.hasCoproduct B' hB'
  have := h5.coproduct_cofibrant (fun _ : ℕ ↦ B) (fun _ ↦ inferInstance)
  have hc : Cofibration (Limits.Sigma.map t : ∐ (fun _ : ℕ ↦ B) ⟶ ∐ B') :=
    h5.coproduct_cofibration t (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  have hw : WeakEquivalence (Limits.Sigma.map t : ∐ (fun _ : ℕ ↦ B) ⟶ ∐ B') :=
    h5t t (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  let fold : ∐ (fun _ : ℕ ↦ B) ⟶ B := Sigma.desc (fun _ ↦ 𝟙 B)
  let sq := IsPushout.of_hasPushout (Limits.Sigma.map t) fold
  have : WeakEquivalence (pushout.inr (Limits.Sigma.map t) fold) := weakEquivalence_of_isPushout sq
  refine ⟨pushout (Limits.Sigma.map t) fold, pushout.inr _ _,
    fun n ↦ Sigma.ι B' n ≫ pushout.inl _ _, inferInstance, fun n ↦ ?_⟩
  have h₁ : t n ≫ Sigma.ι B' n = Sigma.ι (fun _ : ℕ ↦ B) n ≫ Limits.Sigma.map t := by simp
  rw [← Category.assoc, h₁, Category.assoc, pushout.condition, ← Category.assoc]
  simp [fold]

end ABCCofibrations
