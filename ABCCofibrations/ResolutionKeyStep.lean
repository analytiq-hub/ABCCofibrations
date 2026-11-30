/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedComma
public import ABCCofibrations.ResolutionSliceContraction
public import ABCCofibrations.ResolutionTelescope

/-! # P4: the key step for the telescoped resolution

Let `Ẽ = T(Δ′D)` with `q : Ẽ ⥤ D`. For a Reedy cofibrant `Ẽ`-diagram `X` inverting
the arrows over isomorphisms of `D`, the map `X ((d), a 0) ⟶ colim_{(q ↓ d)} X` is
a weak equivalence (`TelescopedResolution.weakEquivalence_colimit_ι`), assuming T3c
and two out of six. CF6 is not used.

The contraction is the paper's `aᵈ` ("append `d`") of `(pₜ ↓ d)`, with
`α : 𝟭 ⟶ aᵈ` and `β : cᵈ ⟶ aᵈ` (`ResolutionSliceContraction.lean`). It adds one
vertex, its objects end at `d` with identity structure map, and the centre `(d)`
has degree `0`, so `Telescoped.weakEquivalence_colimit_ι_comma` applies.

This is property P4 of `docs/mathematics/homotopy-colimits-without-cf6.md`. It
differs from the note's statement in one respect: `X` inverts the arrows over
isomorphisms of `D`, not only those over identities. Reedy replacements of `q^* F`
have this property.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

variable {D : Type} [SmallCategory D]

/-- A map that is heterogeneously equal to an identity, with matching source, is
invertible. -/
theorem isIso_of_heq_id {a b : D} (f : a ⟶ b) (ha : a = b) (h : HEq f (𝟙 b)) : IsIso f := by
  subst ha
  rw [eq_of_heq h]
  infer_instance

instance (d : D) (x : CostructuredArrow (resolutionTerminal D ⋙ 𝟭 D) d) :
    IsIso ((resolutionSliceAppend d).obj x).hom :=
  isIso_of_heq_id _ (resolutionSliceAppend_obj_last d x) (resolutionSliceAppend_hom d x)

instance (d : D) : IsIso (resolutionSliceCenter d).hom :=
  inferInstanceAs (IsIso (𝟙 d))

namespace TelescopedResolution

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- **P4, the key step for `Ẽ`.** Assume T3c and two out of six. For a Reedy
cofibrant `Ẽ`-diagram `X` inverting the arrows over isomorphisms of `D`, the map
`X ((d), a 0) ⟶ colim_{(q ↓ d)} X` is a weak equivalence. Only CF5 is used beyond
CF1–CF4. -/
theorem weakEquivalence_colimit_ι (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M)
    (X : TelescopedResolution D ⥤ M) [∀ t, HasColimit (latchingDiagram X t)]
    (hX : IsReedyCofibrant X)
    (hq : ∀ {s t : TelescopedResolution D} (f : s ⟶ t), IsIso ((telescopedTerminal D).map f) →
      WeakEquivalence (X.map f))
    (d : D) [HasColimit (CostructuredArrow.proj (telescopedTerminal D) d ⋙ X)] :
    WeakEquivalence (colimit.ι (CostructuredArrow.proj (telescopedTerminal D) d ⋙ X)
      (CostructuredArrow.mk (Y := Telescoped.withZ (resolutionSingleton d) (Zigzag.a 0)
        (Nat.zero_le _)) (𝟙 d))) := by
  have : HasColimit (CostructuredArrow.proj
      (Telescoped.q (deg := resolutionDeg D) (resolutionTerminal D ⋙ 𝟭 D)) d ⋙ X) := ‹_›
  exact Telescoped.weakEquivalence_colimit_ι_comma (p := resolutionTerminal D ⋙ 𝟭 D) d h5 h5t
      h26 hT (fun f ↦ resolutionDeg_cond D f) (A := resolutionSliceAppend d)
      (fun x ↦ (resolutionSliceAppend_len d x).le) (resolutionSliceCenter d) rfl
      (resolutionSliceToAppend d) (resolutionSliceCenterToAppend d) X hX hq

end TelescopedResolution

end ABCCofibrations
