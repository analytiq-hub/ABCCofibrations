/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedResolution
public import ABCCofibrations.SemisimplicialResolution

/-! # The telescoped resolution `Ẽ = T(Δ′D)`

For a small category `D`, the telescoped resolution is the telescope of the
direct resolution `Δ′D` with respect to the simplex length, together with
`q : Ẽ ⥤ D`, the terminal projection after forgetting the zigzag coordinate.

Theorem 9.4.2(1)(a)–(c) hold for `q` using CF5 but not CF6: relative colimits
along `q` of Reedy cofibrant diagrams exist and are pointwise cofibrant, and
they preserve Reedy cofibrations and levelwise weak equivalences of Reedy
cofibrant diagrams. These are the CF6-free replacements for the uses of
`colim_{p_t}` in §9.5 (properties P2 and P3 of
`docs/mathematics/homotopy-colimits-without-cf6.md`).
-/

@[expose] public section

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

variable (D : Type) [SmallCategory D]

/-- The telescoped resolution `Ẽ = T(Δ′D)`. -/
abbrev TelescopedResolution := Telescoped (resolutionDeg D)

/-- The projection `q : Ẽ ⥤ D`. -/
abbrev telescopedTerminal : TelescopedResolution D ⥤ D :=
  Telescoped.q (deg := resolutionDeg D) (resolutionTerminal D)

instance : IsDirect (TelescopedResolution D) :=
  Telescoped.isDirect (fun f ↦ resolutionDeg_cond D f)

namespace TelescopedResolution

variable {D} {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- Colimits of Reedy cofibrant `Ẽ`-diagrams exist and are cofibrant, without CF6. -/
theorem exists_colimit (h5 : CoproductCofibrationAxiom.{0} M) (X : TelescopedResolution D ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X) :
    ∃ _ : HasColimit X, IsCofibrant (colimit X) :=
  Telescoped.exists_colimit (fun f ↦ resolutionDeg_cond D f) h5 X hX

/-- **Theorem 9.4.2(1)(a)** for `q : Ẽ ⥤ D`, without CF6. -/
theorem reedyCofibrant_leftKanExtension (h5 : CoproductCofibrationAxiom.{0} M)
    (X : TelescopedResolution D ⥤ M) [∀ t, HasColimit (latchingDiagram X t)]
    (hX : IsReedyCofibrant X) :
    ∃ (_ : (telescopedTerminal D).HasPointwiseLeftKanExtension X),
      ∀ d, IsCofibrant (((telescopedTerminal D).leftKanExtension X).obj d) :=
  Telescoped.reedyCofibrant_leftKanExtension_q (fun f ↦ resolutionDeg_cond D f) _ h5 X hX

/-- **Theorem 9.4.2(1)(b)** for `q : Ẽ ⥤ D`, without CF6. -/
theorem cofibration_pointwiseLeftKanMap (h5 : CoproductCofibrationAxiom.{0} M)
    {X Y : TelescopedResolution D ⥤ M} [∀ t, HasColimit (latchingDiagram X t)]
    [∀ t, HasColimit (latchingDiagram Y t)] {f : X ⟶ Y} (hf : IsReedyCofibration f) :
    ∃ (_ : (telescopedTerminal D).HasPointwiseLeftKanExtension X)
      (_ : (telescopedTerminal D).HasPointwiseLeftKanExtension Y),
      ∀ d, Cofibration ((pointwiseLeftKanMap (telescopedTerminal D) f).app d) :=
  Telescoped.cofibration_pointwiseLeftKanMap_q (fun f ↦ resolutionDeg_cond D f) _ h5 hf

/-- **Theorem 9.4.2(1)(c)** for `q : Ẽ ⥤ D`, without CF6. -/
theorem weakEquivalence_pointwiseLeftKanMap (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M) {X Y : TelescopedResolution D ⥤ M}
    [∀ t, HasColimit (latchingDiagram X t)] [∀ t, HasColimit (latchingDiagram Y t)]
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hw : ∀ t, WeakEquivalence (f.app t)) :
    ∃ (_ : (telescopedTerminal D).HasPointwiseLeftKanExtension X)
      (_ : (telescopedTerminal D).HasPointwiseLeftKanExtension Y),
      ∀ d, WeakEquivalence ((pointwiseLeftKanMap (telescopedTerminal D) f).app d) :=
  Telescoped.weakEquivalence_pointwiseLeftKanMap_q (fun f ↦ resolutionDeg_cond D f) _ h5 h5t hX hY
    f hw

end TelescopedResolution

end ABCCofibrations
