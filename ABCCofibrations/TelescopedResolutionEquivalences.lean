/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ResolutionKeyStep
public import ABCCofibrations.ResolutionColimitEquivalences

/-! # Proposition 9.5.4′ for the telescoped resolution

Let `Ẽ = T(Δ′D)` with `q : Ẽ ⥤ D`. Call an `Ẽ`-diagram *restricted* if it
inverts the arrows over isomorphisms of `D` (`IsTelescopedRestricted`). For
Reedy cofibrant restricted `X, X′`, assuming T3c and two out of six:

* (a) a map `f : X ⟶ q* Y` is a pointwise weak equivalence iff each adjoint map
  `colim_{(q ↓ d)} X ⟶ Y_d` is a weak equivalence
  (`telescoped_adjoint_weakEquivalence_iff`);
* (b) a map `f : X ⟶ X′` is a pointwise weak equivalence iff each induced map
  `colim_{(q ↓ d)} X ⟶ colim_{(q ↓ d)} X′` is a weak equivalence
  (`telescoped_colimMap_weakEquivalence_iff`).

The proof follows `ResolutionColimitEquivalences.lean`, with P4
(`TelescopedResolution.weakEquivalence_colimit_ι`) as input. One more step is
needed: a map of restricted diagrams that is a weak equivalence at every
`((d), a 0)` is one everywhere. Along the column `z ↦ ((d), z)` this is
`Zigzag.weakEquivalence_app_of_a_zero`, and the last vertex `((xₙ), z) ⟶ (x, z)`
lies over an identity. CF6 is not used.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

namespace Zigzag

/-- A map of homotopically constant zigzags that is a weak equivalence at `a 0`
is a weak equivalence everywhere. -/
theorem weakEquivalence_app_of_a_zero {P P' : Zigzag ⥤ M} (f : P ⟶ P')
    (hP : ∀ {x y : Zigzag} (g : x ⟶ y), WeakEquivalence (P.map g))
    (hP' : ∀ {x y : Zigzag} (g : x ⟶ y), WeakEquivalence (P'.map g))
    (h0 : WeakEquivalence (f.app (a 0))) (z : Zigzag) : WeakEquivalence (f.app z) := by
  have hb (n : ℕ) (h : WeakEquivalence (f.app (a n))) : WeakEquivalence (f.app (b n)) := by
    have := hP (homOfLE (a_le_b n))
    have := hP' (homOfLE (a_le_b n))
    have : WeakEquivalence (P.map (homOfLE (a_le_b n)) ≫ f.app (b n)) := by
      rw [f.naturality]
      infer_instance
    exact weakEquivalence_of_precomp (P.map (homOfLE (a_le_b n))) _
  have ha (n : ℕ) : WeakEquivalence (f.app (a n)) := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      have := hb n ih
      have := hP (homOfLE (a_succ_le_b n))
      have := hP' (homOfLE (a_succ_le_b n))
      have : WeakEquivalence (f.app (a (n + 1)) ≫ P'.map (homOfLE (a_succ_le_b n))) := by
        rw [← f.naturality]
        infer_instance
      exact weakEquivalence_of_postcomp _ (P'.map (homOfLE (a_succ_le_b n)))
  cases z with
  | a n => exact ha n
  | b n => exact hb n (ha n)

end Zigzag

namespace TelescopedResolution

variable {D : Type} [SmallCategory D]

/-- An `Ẽ`-diagram is restricted if it inverts the arrows over isomorphisms of `D`. -/
def IsTelescopedRestricted (X : TelescopedResolution D ⥤ M) : Prop :=
  ∀ {s t : TelescopedResolution D} (f : s ⟶ t), IsIso ((telescopedTerminal D).map f) →
    WeakEquivalence (X.map f)

/-- Pullbacks along `q` are restricted. -/
theorem isTelescopedRestricted_comp (Y : D ⥤ M) :
    IsTelescopedRestricted (telescopedTerminal D ⋙ Y) := by
  intro s t f hf
  exact weakEquivalence_of_isIso (Y.map ((telescopedTerminal D).map f))

/-- The point `((d), z)` of `Ẽ`. -/
abbrev point (d : D) (z : Zigzag) : TelescopedResolution D :=
  Telescoped.withZ (resolutionSingleton d) z (Nat.zero_le _)

/-- The object `((d), a 0) →1 d` of `(q ↓ d)`. -/
abbrev center (d : D) : CostructuredArrow (telescopedTerminal D) d :=
  CostructuredArrow.mk (Y := point d (Zigzag.a 0)) (𝟙 d)

/-- The selection of the last vertex `((xₙ), z) ⟶ (x, z)`. -/
def lastVertex (t : TelescopedResolution D) :
    point ((telescopedTerminal D).obj t) t.obj.2 ⟶ t :=
  Telescoped.mkHom (resolutionLastVertex t.obj.1) le_rfl

theorem isIso_map_lastVertex (t : TelescopedResolution D) :
    IsIso ((telescopedTerminal D).map (lastVertex t)) := by
  change IsIso ((resolutionTerminal D).map (resolutionLastVertex t.obj.1))
  rw [resolutionTerminal_map_lastVertex]
  infer_instance

/-- The column `z ↦ ((d), z)`. -/
abbrev column (d : D) : Zigzag ⥤ TelescopedResolution D :=
  Telescoped.eColumn (deg := resolutionDeg D) (resolutionSingleton d) rfl

theorem isIso_map_column (d : D) {z z' : Zigzag} (g : z ⟶ z') :
    IsIso ((telescopedTerminal D).map ((column d).map g)) := by
  change IsIso ((resolutionTerminal D).map (𝟙 _))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

/-- A map of restricted diagrams that is a weak equivalence at every point
`((d), a 0)` is a pointwise weak equivalence. -/
theorem weakEquivalence_app_of_points {X X' : TelescopedResolution D ⥤ M}
    (hX : IsTelescopedRestricted X) (hX' : IsTelescopedRestricted X') (f : X ⟶ X')
    (hs : ∀ d : D, WeakEquivalence (f.app (point d (Zigzag.a 0))))
    (t : TelescopedResolution D) : WeakEquivalence (f.app t) := by
  have hcol (d : D) (z : Zigzag) : WeakEquivalence (f.app (point d z)) :=
    Zigzag.weakEquivalence_app_of_a_zero (Functor.whiskerLeft (column d) f)
      (fun g ↦ hX _ (isIso_map_column d g)) (fun g ↦ hX' _ (isIso_map_column d g)) (hs d) z
  have := hX _ (isIso_map_lastVertex t)
  have := hX' _ (isIso_map_lastVertex t)
  have := hcol ((telescopedTerminal D).obj t) t.obj.2
  have : WeakEquivalence (X.map (lastVertex t) ≫ f.app t) := by
    rw [f.naturality]
    infer_instance
  exact weakEquivalence_of_precomp (X.map (lastVertex t)) _

/-- The comma diagram `(q ↓ d) ⥤ M` of an `Ẽ`-diagram. -/
abbrev commaDiagram (d : D) (X : TelescopedResolution D ⥤ M) :
    CostructuredArrow (telescopedTerminal D) d ⥤ M :=
  CostructuredArrow.proj (telescopedTerminal D) d ⋙ X

/-- The adjoint of `f : X ⟶ q* Y` at `d`, on `colim_{(q ↓ d)} X`. -/
def adjointCocone {X : TelescopedResolution D ⥤ M} {Y : D ⥤ M}
    (f : X ⟶ telescopedTerminal D ⋙ Y) (d : D) : Cocone (commaDiagram d X) where
  pt := Y.obj d
  ι :=
    { app := fun x ↦ f.app x.left ≫ Y.map x.hom
      naturality := fun x x' g ↦ by
        change X.map g.left ≫ f.app x'.left ≫ Y.map x'.hom = (f.app x.left ≫ Y.map x.hom) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, f.naturality, Category.assoc,
          CategoryTheory.Functor.comp_map, ← Y.map_comp]
        exact congrArg (f.app x.left ≫ Y.map ·) (CostructuredArrow.w g) }

variable (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)
  (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
  (hT : Zigzag.ConstantTelescopeAxiom M)

include h5 h5t h26 hT in
/-- P4 with existence of the comma colimits. -/
theorem exists_weakEquivalence_colimit_ι (X : TelescopedResolution D ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hXR : IsReedyCofibrant X)
    (hX : IsTelescopedRestricted X) (d : D) :
    ∃ _ : HasColimit (commaDiagram d X),
      WeakEquivalence (colimit.ι (commaDiagram d X) (center d)) := by
  obtain ⟨hK, -⟩ := reedyCofibrant_leftKanExtension h5 X hXR
  have : HasColimit (commaDiagram d X) := hK d
  exact ⟨this, weakEquivalence_colimit_ι h5 h5t h26 hT X hXR hX d⟩

include h5 h5t h26 hT in
/-- **Proposition 9.5.4′(a).** Assume T3c and two out of six. For Reedy
cofibrant restricted `X`, a map `f : X ⟶ q* Y` is a pointwise weak equivalence
iff all its adjoint maps `colim_{(q ↓ d)} X ⟶ Y_d` are weak equivalences. -/
theorem telescoped_adjoint_weakEquivalence_iff (X : TelescopedResolution D ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hXR : IsReedyCofibrant X)
    (hX : IsTelescopedRestricted X) {Y : D ⥤ M} (f : X ⟶ telescopedTerminal D ⋙ Y) :
    ∃ _ : ∀ d, HasColimit (commaDiagram d X),
      ((∀ t, WeakEquivalence (f.app t)) ↔
        ∀ d, WeakEquivalence (colimit.desc _ (adjointCocone f d))) := by
  choose hc hι using exists_weakEquivalence_colimit_ι h5 h5t h26 hT X hXR hX
  refine ⟨hc, ?_⟩
  have key (d : D) : colimit.ι (commaDiagram d X) (center d) ≫
      colimit.desc _ (adjointCocone f d) = f.app (point d (Zigzag.a 0)) := by
    rw [colimit.ι_desc]
    exact (congrArg (f.app (point d (Zigzag.a 0)) ≫ ·) (Y.map_id d)).trans (Category.comp_id _)
  constructor
  · intro hf d
    have := hι d
    have : WeakEquivalence (colimit.ι (commaDiagram d X) (center d) ≫
        colimit.desc _ (adjointCocone f d)) := by
      rw [key]
      exact hf _
    exact weakEquivalence_of_precomp (colimit.ι (commaDiagram d X) (center d)) _
  · intro hd
    refine weakEquivalence_app_of_points hX (isTelescopedRestricted_comp Y) f (fun d ↦ ?_)
    have := hι d
    have := hd d
    rw [← key]
    infer_instance

include h5 h5t h26 hT in
/-- **Proposition 9.5.4′(b).** Assume T3c and two out of six. For Reedy
cofibrant restricted `X, X′`, a map `f : X ⟶ X′` is a pointwise weak equivalence
iff the induced maps `colim_{(q ↓ d)} X ⟶ colim_{(q ↓ d)} X′` are weak
equivalences. -/
theorem telescoped_colimMap_weakEquivalence_iff (X X' : TelescopedResolution D ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] [∀ t, HasColimit (latchingDiagram X' t)]
    (hXR : IsReedyCofibrant X) (hX'R : IsReedyCofibrant X')
    (hX : IsTelescopedRestricted X) (hX' : IsTelescopedRestricted X') (f : X ⟶ X') :
    ∃ (_ : ∀ d, HasColimit (commaDiagram d X)) (_ : ∀ d, HasColimit (commaDiagram d X')),
      ((∀ t, WeakEquivalence (f.app t)) ↔
        ∀ d, WeakEquivalence (colimMap
          (Functor.whiskerLeft (CostructuredArrow.proj (telescopedTerminal D) d) f))) := by
  choose hc hι using exists_weakEquivalence_colimit_ι h5 h5t h26 hT X hXR hX
  choose hc' hι' using exists_weakEquivalence_colimit_ι h5 h5t h26 hT X' hX'R hX'
  refine ⟨hc, hc', ?_⟩
  have key (d : D) : colimit.ι (commaDiagram d X) (center d) ≫
      colimMap (Functor.whiskerLeft (CostructuredArrow.proj (telescopedTerminal D) d) f) =
      f.app (point d (Zigzag.a 0)) ≫ colimit.ι (commaDiagram d X') (center d) := by
    rw [ι_colimMap]
    rfl
  constructor
  · intro hf d
    have := hι d
    have := hι' d
    have := hf (point d (Zigzag.a 0))
    have : WeakEquivalence (colimit.ι (commaDiagram d X) (center d) ≫
        colimMap (Functor.whiskerLeft (CostructuredArrow.proj (telescopedTerminal D) d) f)) := by
      rw [key]
      infer_instance
    exact weakEquivalence_of_precomp (colimit.ι (commaDiagram d X) (center d)) _
  · intro hd
    refine weakEquivalence_app_of_points hX hX' f (fun d ↦ ?_)
    have := hι d
    have := hι' d
    have := hd d
    have : WeakEquivalence (f.app (point d (Zigzag.a 0)) ≫
        colimit.ι (commaDiagram d X') (center d)) := by
      rw [← key]
      infer_instance
    exact weakEquivalence_of_postcomp _ (colimit.ι (commaDiagram d X') (center d))

include h5 h5t h26 hT in
/-- P4 in Kan extension form: for Reedy cofibrant restricted `X`, the pointwise
left Kan extension `colim_q X` exists, and its unit `X ((d), a 0) ⟶ (colim_q X)_d`
is a weak equivalence. -/
theorem weakEquivalence_leftKanExtensionUnit (X : TelescopedResolution D ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hXR : IsReedyCofibrant X)
    (hX : IsTelescopedRestricted X) :
    ∃ _ : (telescopedTerminal D).HasPointwiseLeftKanExtension X, ∀ d : D,
      WeakEquivalence (((telescopedTerminal D).leftKanExtensionUnit X).app
        (point d (Zigzag.a 0))) := by
  choose hc hι using exists_weakEquivalence_colimit_ι h5 h5t h26 hT X hXR hX
  have hK : (telescopedTerminal D).HasPointwiseLeftKanExtension X := fun d ↦ hc d
  refine ⟨hK, fun d ↦ ?_⟩
  have h := (telescopedTerminal D).leftKanExtensionUnit_leftKanExtensionObjIsoColimit_hom X
    (point d (Zigzag.a 0))
  have : WeakEquivalence (((telescopedTerminal D).leftKanExtensionUnit X).app
      (point d (Zigzag.a 0)) ≫ ((telescopedTerminal D).leftKanExtensionObjIsoColimit X
      ((telescopedTerminal D).obj (point d (Zigzag.a 0)))).hom) := by
    rw [h]
    exact hι d
  have := weakEquivalence_of_isIso ((telescopedTerminal D).leftKanExtensionObjIsoColimit X
      ((telescopedTerminal D).obj (point d (Zigzag.a 0)))).hom
  exact weakEquivalence_of_postcomp _ ((telescopedTerminal D).leftKanExtensionObjIsoColimit X
      ((telescopedTerminal D).obj (point d (Zigzag.a 0)))).hom

end TelescopedResolution

end ABCCofibrations
