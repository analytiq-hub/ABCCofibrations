/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ZigzagShift

/-! # Telescopic weak equivalences

A map `f : G ⟶ G'` of zigzag diagrams is a *telescopic weak equivalence*
(`TelWE f`) if some lift of `f` to Reedy cofibrant presentations
(`Zigzag.Lift`) induces a weak equivalence of colimits. By choice independence
(T0), every lift then does (`TelWE.colimMap`). Telescopic weak equivalences
contain the levelwise weak equivalences, are closed under composition, satisfy
two out of three (and two out of six when the weak equivalences of `M` do), and
contain the structure maps `Y ⟶ Y[1]` of sequences by the shift lemma. CF6 is not
used.

This calculus phrases step 5 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6) entirely in terms of
maps of strict sequences.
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

/-- A telescopic weak equivalence: some lift induces a weak equivalence of telescopes. -/
def TelWE {G G' : Zigzag ⥤ M} (f : G ⟶ G') : Prop :=
  ∃ (L : Lift M f) (_ : HasColimit L.P) (_ : HasColimit L.Q), WeakEquivalence (colimMap L.φ)

variable (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)
include h5

omit h5 in
/-- A presentation of the source extends to a lift. -/
theorem exists_lift_from {G G' : Zigzag ⥤ M} (h5 : CoproductCofibrationAxiom.{0} M)
    (f : G ⟶ G') {P : Zigzag ⥤ M}
    [∀ d, HasColimit (latchingDiagram P d)] (hP : IsReedyCofibrant P) (r : P ⟶ G)
    (hr : ∀ d, WeakEquivalence (r.app d)) :
    ∃ (L : Lift M f), L.P = P := by
  obtain ⟨Q, _, φ, s, hφ, hs, hfac⟩ := reedy_factorization h5 hP (r ≫ f)
  exact ⟨⟨P, Q, hP, hφ.2.1, r, s, hr, hs, φ, hfac⟩, rfl⟩

/-- Every map of zigzag diagrams has a lift. -/
theorem exists_lift {G G' : Zigzag ⥤ M} (f : G ⟶ G') : Nonempty (Lift M f) := by
  obtain ⟨P, _, r, hP, hr⟩ := exists_reedyReplacement h5 G
  obtain ⟨L, -⟩ := exists_lift_from h5 f hP r hr
  exact ⟨L⟩

include h5t

/-- By choice independence, every lift of a telescopic weak equivalence induces a
weak equivalence of telescopes. -/
theorem TelWE.colimMap {G G' : Zigzag ⥤ M} {f : G ⟶ G'} (hf : TelWE f) (L : Lift M f)
    [HasColimit L.P] [HasColimit L.Q] : WeakEquivalence (Limits.colimMap L.φ) := by
  obtain ⟨L', _, _, h⟩ := hf
  exact (Lift.weakEquivalence_colimMap_iff h5 h5t L' L).1 h

omit [ABCPrecofibrationCategory M] h5 h5t in
/-- It suffices to check one lift. -/
theorem telWE_of_lift {G G' : Zigzag ⥤ M} {f : G ⟶ G'} (L : Lift M f)
    [HasColimit L.P] [HasColimit L.Q] (h : WeakEquivalence (Limits.colimMap L.φ)) : TelWE f :=
  ⟨L, inferInstance, inferInstance, h⟩

/-- Levelwise weak equivalences are telescopic weak equivalences. -/
theorem telWE_of_levelwise {G G' : Zigzag ⥤ M} (f : G ⟶ G')
    (hf : ∀ z, WeakEquivalence (f.app z)) : TelWE f := by
  obtain ⟨P, _, r, hP, hr⟩ := exists_reedyReplacement h5 G
  obtain ⟨Q, _, φ, s, hφ, hs, hfac⟩ := reedy_factorization h5 hP (r ≫ f)
  let L : Lift M f := ⟨P, Q, hP, hφ.2.1, r, s, hr, hs, φ, hfac⟩
  have hφw := weakEquivalence_app_of_fac hfac hs (fun z ↦ by
    have := hr z
    have := hf z
    rw [NatTrans.comp_app]
    infer_instance)
  obtain ⟨_, _, h⟩ := weakEquivalence_colimMap h5 h5t φ hP hφ.2.1 hφw
  exact ⟨L, inferInstance, inferInstance, h⟩

omit h5t in
/-- Three composable lifts with a common presentation at each step. -/
theorem exists_lifts₃ {G₀ G₁ G₂ G₃ : Zigzag ⥤ M} (f : G₀ ⟶ G₁) (g : G₁ ⟶ G₂) (k : G₂ ⟶ G₃) :
    ∃ (P₀ P₁ P₂ P₃ : Zigzag ⥤ M) (_ : ∀ d, HasColimit (latchingDiagram P₀ d))
      (_ : ∀ d, HasColimit (latchingDiagram P₁ d)) (_ : ∀ d, HasColimit (latchingDiagram P₂ d))
      (_ : ∀ d, HasColimit (latchingDiagram P₃ d)) (_ : IsReedyCofibrant P₀)
      (_ : IsReedyCofibrant P₁) (_ : IsReedyCofibrant P₂) (_ : IsReedyCofibrant P₃)
      (r₀ : P₀ ⟶ G₀) (r₁ : P₁ ⟶ G₁) (r₂ : P₂ ⟶ G₂) (r₃ : P₃ ⟶ G₃)
      (_ : ∀ d, WeakEquivalence (r₀.app d)) (_ : ∀ d, WeakEquivalence (r₁.app d))
      (_ : ∀ d, WeakEquivalence (r₂.app d)) (_ : ∀ d, WeakEquivalence (r₃.app d))
      (φ₁ : P₀ ⟶ P₁) (φ₂ : P₁ ⟶ P₂) (φ₃ : P₂ ⟶ P₃),
      φ₁ ≫ r₁ = r₀ ≫ f ∧ φ₂ ≫ r₂ = r₁ ≫ g ∧ φ₃ ≫ r₃ = r₂ ≫ k := by
  obtain ⟨P₀, _, r₀, h₀, w₀⟩ := exists_reedyReplacement h5 G₀
  obtain ⟨P₁, _, φ₁, r₁, hφ₁, w₁, e₁⟩ := reedy_factorization h5 h₀ (r₀ ≫ f)
  obtain ⟨P₂, _, φ₂, r₂, hφ₂, w₂, e₂⟩ := reedy_factorization h5 hφ₁.2.1 (r₁ ≫ g)
  obtain ⟨P₃, _, φ₃, r₃, hφ₃, w₃, e₃⟩ := reedy_factorization h5 hφ₂.2.1 (r₂ ≫ k)
  exact ⟨P₀, P₁, P₂, P₃, inferInstance, inferInstance, inferInstance, inferInstance, h₀,
    hφ₁.2.1, hφ₂.2.1, hφ₃.2.1, r₀, r₁, r₂, r₃, w₀, w₁, w₂, w₃, φ₁, φ₂, φ₃, e₁, e₂, e₃⟩

/-- The calculus of telescopic weak equivalences, through three composable lifts. -/
theorem telWE_three {G₀ G₁ G₂ G₃ : Zigzag ⥤ M} (f : G₀ ⟶ G₁) (g : G₁ ⟶ G₂) (k : G₂ ⟶ G₃) :
    ∃ (A₀ A₁ A₂ A₃ : M) (u : A₀ ⟶ A₁) (v : A₁ ⟶ A₂) (w : A₂ ⟶ A₃),
      (TelWE f ↔ WeakEquivalence u) ∧ (TelWE g ↔ WeakEquivalence v) ∧
      (TelWE k ↔ WeakEquivalence w) ∧ (TelWE (f ≫ g) ↔ WeakEquivalence (u ≫ v)) ∧
      (TelWE (g ≫ k) ↔ WeakEquivalence (v ≫ w)) := by
  obtain ⟨P₀, P₁, P₂, P₃, _, _, _, _, h₀, h₁, h₂, h₃, r₀, r₁, r₂, r₃, w₀, w₁, w₂, w₃,
    φ₁, φ₂, φ₃, e₁, e₂, e₃⟩ := exists_lifts₃ h5 f g k
  obtain ⟨_, -⟩ := exists_colimit h5 P₀ h₀
  obtain ⟨_, -⟩ := exists_colimit h5 P₁ h₁
  obtain ⟨_, -⟩ := exists_colimit h5 P₂ h₂
  obtain ⟨_, -⟩ := exists_colimit h5 P₃ h₃
  let L₁ : Lift M f := ⟨P₀, P₁, h₀, h₁, r₀, r₁, w₀, w₁, φ₁, e₁⟩
  let L₂ : Lift M g := ⟨P₁, P₂, h₁, h₂, r₁, r₂, w₁, w₂, φ₂, e₂⟩
  let L₃ : Lift M k := ⟨P₂, P₃, h₂, h₃, r₂, r₃, w₂, w₃, φ₃, e₃⟩
  let L₁₂ : Lift M (f ≫ g) := ⟨P₀, P₂, h₀, h₂, r₀, r₂, w₀, w₂, φ₁ ≫ φ₂, by
    rw [Category.assoc, e₂, ← Category.assoc, e₁, Category.assoc]⟩
  let L₂₃ : Lift M (g ≫ k) := ⟨P₁, P₃, h₁, h₃, r₁, r₃, w₁, w₃, φ₂ ≫ φ₃, by
    rw [Category.assoc, e₃, ← Category.assoc, e₂, Category.assoc]⟩
  refine ⟨_, _, _, _, Limits.colimMap φ₁, Limits.colimMap φ₂, Limits.colimMap φ₃,
    ⟨fun h ↦ h.colimMap h5 h5t L₁, fun h ↦ telWE_of_lift L₁ h⟩,
    ⟨fun h ↦ h.colimMap h5 h5t L₂, fun h ↦ telWE_of_lift L₂ h⟩,
    ⟨fun h ↦ h.colimMap h5 h5t L₃, fun h ↦ telWE_of_lift L₃ h⟩, ?_, ?_⟩
  · rw [← colimMap_comp']
    exact ⟨fun h ↦ h.colimMap h5 h5t L₁₂, fun h ↦ telWE_of_lift L₁₂ h⟩
  · rw [← colimMap_comp']
    exact ⟨fun h ↦ h.colimMap h5 h5t L₂₃, fun h ↦ telWE_of_lift L₂₃ h⟩

theorem TelWE.comp {G₀ G₁ G₂ : Zigzag ⥤ M} {f : G₀ ⟶ G₁} {g : G₁ ⟶ G₂} (hf : TelWE f)
    (hg : TelWE g) : TelWE (f ≫ g) := by
  obtain ⟨_, _, _, _, u, v, -, hu, hv, -, huv, -⟩ := telWE_three h5 h5t f g (𝟙 G₂)
  have := hu.1 hf
  have := hv.1 hg
  exact huv.2 inferInstance

theorem TelWE.of_comp_left {G₀ G₁ G₂ : Zigzag ⥤ M} {f : G₀ ⟶ G₁} {g : G₁ ⟶ G₂}
    (hf : TelWE f) (hfg : TelWE (f ≫ g)) : TelWE g := by
  obtain ⟨_, _, _, _, u, v, -, hu, hv, -, huv, -⟩ := telWE_three h5 h5t f g (𝟙 G₂)
  have := hu.1 hf
  have := huv.1 hfg
  exact hv.2 (weakEquivalence_of_precomp u v)

theorem TelWE.of_comp_right {G₀ G₁ G₂ : Zigzag ⥤ M} {f : G₀ ⟶ G₁} {g : G₁ ⟶ G₂}
    (hg : TelWE g) (hfg : TelWE (f ≫ g)) : TelWE f := by
  obtain ⟨_, _, _, _, u, v, -, hu, hv, -, huv, -⟩ := telWE_three h5 h5t f g (𝟙 G₂)
  have := hv.1 hg
  have := huv.1 hfg
  exact hu.2 (weakEquivalence_of_postcomp u v)

/-- Two out of six for telescopic weak equivalences. -/
theorem TelWE.of_twoOutOfSix
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    {G₀ G₁ G₂ G₃ : Zigzag ⥤ M} {f : G₀ ⟶ G₁} {g : G₁ ⟶ G₂} {k : G₂ ⟶ G₃}
    (hfg : TelWE (f ≫ g)) (hgk : TelWE (g ≫ k)) : TelWE k := by
  obtain ⟨_, _, _, _, u, v, w, -, -, hw, huv, hvw⟩ := telWE_three h5 h5t f g k
  exact hw.2 (h26 u v w (huv.1 hfg) (hvw.1 hgk))

/-- **The shift lemma** as a telescopic weak equivalence. -/
theorem telWE_shift (Y : ℕ ⥤ M) [∀ n, IsCofibrant (Y.obj n)] :
    TelWE (Functor.whiskerLeft proj (shiftNat Y)) := by
  obtain ⟨L⟩ := exists_lift h5 (Functor.whiskerLeft proj (shiftNat Y))
  obtain ⟨_, -⟩ := exists_colimit h5 L.P L.reedyP
  obtain ⟨_, -⟩ := exists_colimit h5 L.Q L.reedyQ
  exact telWE_of_lift L (weakEquivalence_colimMap_shift Y h5 h5t L)

end Zigzag

end ABCCofibrations
