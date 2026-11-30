/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedRightLegs
public import ABCCofibrations.ZigzagTails

/-! # Telescopes over a category with a terminal object

Let `E` have a terminal object `e`, and let `X` be a restricted Reedy cofibrant
diagram on `T(E)`. Assuming T3c, `X (e, z) ⟶ colim X` is a weak equivalence
whenever `deg e ≤ index z` (`weakEquivalence_colimit_ι_of_terminal`).

Over `z` with `deg e ≤ index z`, the comma category `(π ↓ z)` has the terminal
object `(e, z)`, so `(Lan_π X) z ≅ X (e, z)` and the left legs of the telescope are
the zigzag maps of `X`. The right legs are weak equivalences
(`weakEquivalence_lan_map_right`), so T3 for eventually constant zigzags applies.
CF6 is not used.

This is the core of step 3 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

/-- The colimit inclusion at a terminal object is an isomorphism. -/
theorem isIso_colimit_ι_of_isTerminal {J C : Type*} [Category J] [Category C] {j : J}
    (hj : IsTerminal j) (F : J ⥤ C) [HasColimit F] : IsIso (colimit.ι F j) := by
  let e := (colimit.isColimit F).coconePointUniqueUpToIso (colimitOfDiagramTerminal hj F)
  have h : colimit.ι F j ≫ e.hom = 𝟙 _ := by
    refine ((colimit.isColimit F).comp_coconePointUniqueUpToIso_hom
      (colimitOfDiagramTerminal hj F) j).trans ?_
    change F.map (hj.from j) = 𝟙 _
    rw [hj.hom_ext (hj.from j) (𝟙 j), F.map_id]
  rw [(Iso.comp_hom_eq_id e).1 h]
  infer_instance

namespace Telescoped

variable {E : Type} [SmallCategory E] {deg : E → ℕ}

section Terminal

variable {e : E} (he : IsTerminal e)

/-- The object `(e, z)` over `z` is terminal in `(π ↓ z)`. -/
def terminalComma (z : Zigzag) (hz : deg e ≤ Zigzag.index z) :
    IsTerminal (CostructuredArrow.mk (Y := withZ e z hz) (𝟙 z) :
      CostructuredArrow (proj deg) z) :=
  IsTerminal.ofUniqueHom
    (fun j ↦ CostructuredArrow.homMk (mkHom (he.from j.left.obj.1) (leOfHom j.hom))
      (Subsingleton.elim _ _))
    (fun j f ↦ by
      apply CostructuredArrow.hom_ext
      exact hom_ext' (he.hom_ext _ _))

end Terminal

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- **Telescopes over a terminal object.** Assume T3c. For a restricted Reedy
cofibrant diagram on `T(E)`, where `E` has a terminal object `e`, the inclusion
`X (e, z) ⟶ colim X` is a weak equivalence whenever `deg e ≤ index z`. Only CF5 and
two out of six are used beyond CF1–CF4. -/
theorem weakEquivalence_colimit_ι_of_terminal (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M)
    (hdeg : ∀ {x y : E} (f : x ⟶ y), deg x < deg y ∨ ∃ h : x = y, f = eqToHom h)
    {e : E} (he : IsTerminal e)
    (X : Telescoped deg ⥤ M) [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X)
    (hZ : ∀ {s t : Telescoped deg} (f : s ⟶ t), s.obj.1 = t.obj.1 → WeakEquivalence (X.map f))
    [HasColimit X] (z : Zigzag) (hz : deg e ≤ Zigzag.index z) :
    WeakEquivalence (colimit.ι X (withZ e z hz)) := by
  obtain ⟨_, _, hR⟩ := reedyCofibrant_lan hdeg h5 X hX
  let Λ := (proj deg).leftKanExtension X
  obtain ⟨_, -⟩ := Zigzag.exists_colimit h5 Λ hR
  have hright := weakEquivalence_lan_map_right h5 h5t h26 hdeg X hX hZ
  -- Over `z` past `deg e`, the unit is an isomorphism.
  have hunit (z : Zigzag) (hz : deg e ≤ Zigzag.index z) :
      IsIso (((proj deg).leftKanExtensionUnit X).app (withZ e z hz)) := by
    have h := Functor.leftKanExtensionUnit_leftKanExtensionObjIsoColimit_hom (proj deg) X
      (withZ e z hz)
    have hι : IsIso (colimit.ι (CostructuredArrow.proj (proj deg) z ⋙ X)
        (CostructuredArrow.mk (Y := withZ e z hz) (𝟙 z) : CostructuredArrow (proj deg) z)) :=
      isIso_colimit_ι_of_isTerminal (terminalComma he z hz) _
    have : IsIso (((proj deg).leftKanExtensionUnit X).app (withZ e z hz) ≫
        ((proj deg).leftKanExtensionObjIsoColimit X ((proj deg).obj (withZ e z hz))).hom) := by
      rw [h]
      exact hι
    exact IsIso.of_isIso_comp_right _
      ((proj deg).leftKanExtensionObjIsoColimit X ((proj deg).obj (withZ e z hz))).hom
  -- The left legs past `deg e` are weak equivalences.
  have hleft (n : ℕ) (hn : deg e ≤ n) :
      WeakEquivalence (Λ.map (homOfLE (Zigzag.a_le_b n))) := by
    have ha : deg e ≤ Zigzag.index (Zigzag.a n) := hn
    have hb : deg e ≤ Zigzag.index (Zigzag.b n) := by
      change deg e ≤ n + 1
      omega
    have hnat := ((proj deg).leftKanExtensionUnit X).naturality
      (mkHom (s := withZ e (Zigzag.a n) ha) (t := withZ e (Zigzag.b n) hb) (𝟙 e)
        (Zigzag.a_le_b n))
    have := hunit _ ha
    have := hunit _ hb
    have : WeakEquivalence (X.map (mkHom (s := withZ e (Zigzag.a n) ha)
        (t := withZ e (Zigzag.b n) hb) (𝟙 e) (Zigzag.a_le_b n))) := hZ _ rfl
    have h1 : WeakEquivalence (((proj deg).leftKanExtensionUnit X).app (withZ e _ ha) ≫
        Λ.map (homOfLE (Zigzag.a_le_b n))) := by
      change WeakEquivalence (((proj deg).leftKanExtensionUnit X).app (withZ e _ ha) ≫
        ((proj deg ⋙ Λ).map (mkHom (s := withZ e (Zigzag.a n) ha)
          (t := withZ e (Zigzag.b n) hb) (𝟙 e) (Zigzag.a_le_b n))))
      rw [← hnat]
      have := weakEquivalence_of_isIso (((proj deg).leftKanExtensionUnit X).app (withZ e _ hb))
      infer_instance
    have := weakEquivalence_of_isIso (((proj deg).leftKanExtensionUnit X).app (withZ e _ ha))
    exact weakEquivalence_of_precomp (((proj deg).leftKanExtensionUnit X).app (withZ e _ ha)) _
  -- The colimit inclusion at `(e, a m)`.
  have hιa (m : ℕ) (hm : deg e ≤ m) :
      WeakEquivalence (colimit.ι X (withZ e (Zigzag.a m) hm)) := by
    have hΛ := Zigzag.weakEquivalence_colimit_ι_of_eventually_constant h5 h5t hT m Λ hR hright
      (fun n hn ↦ hleft n (hm.trans hn))
    have hcomp := Functor.ι_colimitIsoOfIsLeftKanExtension_hom Λ
      ((proj deg).leftKanExtensionUnit X) (withZ e (Zigzag.a m) hm)
    have := hunit _ (show deg e ≤ Zigzag.index (Zigzag.a m) from hm)
    have := weakEquivalence_of_isIso
      (((proj deg).leftKanExtensionUnit X).app (withZ e (Zigzag.a m) hm))
    have := weakEquivalence_of_isIso (Λ.colimitIsoOfIsLeftKanExtension
      ((proj deg).leftKanExtensionUnit X)).hom
    rw [← hcomp]
    exact inferInstanceAs (WeakEquivalence
      (((proj deg).leftKanExtensionUnit X).app (withZ e (Zigzag.a m) hm) ≫
        colimit.ι Λ (Zigzag.a m) ≫
          (Λ.colimitIsoOfIsLeftKanExtension ((proj deg).leftKanExtensionUnit X)).hom))
  cases z with
  | a m => exact hιa m hz
  | b m =>
    have hm : deg e ≤ m + 1 := hz
    have hw : WeakEquivalence (X.map (mkHom (s := withZ e (Zigzag.a (m + 1)) hm)
        (t := withZ e (Zigzag.b m) hz) (𝟙 e) (Zigzag.a_succ_le_b m))) := hZ _ rfl
    have := hιa (m + 1) hm
    exact weakEquivalence_of_precomp_of_fac (colimit.w X (mkHom (s := withZ e (Zigzag.a (m + 1)) hm)
      (t := withZ e (Zigzag.b m) hz) (𝟙 e) (Zigzag.a_succ_le_b m)))

end Telescoped

end ABCCofibrations
