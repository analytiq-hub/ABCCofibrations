/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.HomotopyColimitsCF5
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Composition of homotopy colimits (Corollary 9.6.4′)

For functors `u : D₁ ⥤ D₂` and `v : D₂ ⥤ D₃`, the restriction functors satisfy
`ho (u ⋙ v)* = ho v* ⋙ ho u*` on the constructed homotopy categories
(`derivedV₂_restriction_comp`). So left adjoints compose: any left adjoints of
`ho u*`, `ho v*` and `ho (u ⋙ v)*` satisfy `𝕃colim^{u ⋙ v} ≅ 𝕃colim^u ⋙ 𝕃colim^v`
(`homotopyColimitCompIso`). With `homotopyColimit_exists_and_adjoint_of_CF5` this
gives Corollary 9.6.4′ for every CF1–CF5 category, in its saturated structure. CF6 is
not used.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra Localization.Construction

namespace ABCCofibrations

open ABCPrecofibrationCategory TelescopedResolution IsCofibrantApproximation

variable {M : Type u} [Category.{v} M] [CategoryWithWeakEquivalences M]
  {D₁ D₂ D₃ : Type} [SmallCategory D₁] [SmallCategory D₂] [SmallCategory D₃]
  (u : D₁ ⥤ D₂) (w : D₂ ⥤ D₃)

/-- `ho (u ⋙ w)* = ho w* ⋙ ho u*` on the constructed homotopy categories. -/
theorem derivedV₂_restriction_comp :
    derivedV₂ (restriction (u ⋙ w) M) (weakEquivalence_restriction_map (u ⋙ w)) =
      derivedV₂ (restriction w M) (weakEquivalence_restriction_map w) ⋙
        derivedV₂ (restriction u M) (weakEquivalence_restriction_map u) := by
  apply uniq
  change restriction (u ⋙ w) M ⋙ (weakEquivalences (PointwiseDiagram D₁ M)).Q = _
  rw [← Functor.assoc]
  change _ = ((weakEquivalences _).Q ⋙ lift (restriction w M ⋙ (weakEquivalences _).Q) _) ⋙
    lift (restriction u M ⋙ (weakEquivalences _).Q) _
  rw [fac, Functor.assoc, fac]
  rfl

/-- **Composition of homotopy colimits (Corollary 9.6.4′).** Left adjoints of
`ho u*`, `ho w*` and `ho (u ⋙ w)*` satisfy
`𝕃colim^{u ⋙ w} ≅ 𝕃colim^u ⋙ 𝕃colim^w`. -/
noncomputable def homotopyColimitCompIso
    {Lu : (weakEquivalences (PointwiseDiagram D₁ M)).Localization ⥤
      (weakEquivalences (PointwiseDiagram D₂ M)).Localization}
    {Lw : (weakEquivalences (PointwiseDiagram D₂ M)).Localization ⥤
      (weakEquivalences (PointwiseDiagram D₃ M)).Localization}
    {Luw : (weakEquivalences (PointwiseDiagram D₁ M)).Localization ⥤
      (weakEquivalences (PointwiseDiagram D₃ M)).Localization}
    (adju : Lu ⊣ derivedV₂ (restriction u M) (weakEquivalence_restriction_map u))
    (adjw : Lw ⊣ derivedV₂ (restriction w M) (weakEquivalence_restriction_map w))
    (adjuw : Luw ⊣ derivedV₂ (restriction (u ⋙ w) M)
      (weakEquivalence_restriction_map (u ⋙ w))) :
    Luw ≅ Lu ⋙ Lw :=
  Adjunction.leftAdjointUniq adjuw
    ((adju.comp adjw).ofNatIsoRight (eqToIso (derivedV₂_restriction_comp u w).symm))

end ABCCofibrations
