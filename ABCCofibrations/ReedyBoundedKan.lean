/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ReedySmallKanReedy
public import ABCCofibrations.ReedyRelativeBounded
public import ABCCofibrations.ReedyBoundedRelative

/-! # Kan extensions with bounded comma categories

Theorems 9.4.2(1)(a)–(c) and 9.4.3(1)(a)–(b), when every comma category `(u ↓ d)` has
bounded degree, using CF5(1) but not CF6. The source category may have
unbounded degree. This is the situation of the telescoped resolution, whose
projection to the zigzag has comma categories of bounded degree.

The proofs are those of `ReedySmallKan` and `ReedySmallKanReedy`, with the
unbounded colimit lemmas replaced by their bounded versions.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

/-- Colimits over an open full subcategory of a bounded direct category, and the
restriction cofibration, using CF5(1) only. -/
theorem reedyCofibrant_colimit_open_bounded (h5 : CoproductCofibrationAxiom.{w} M) (N : ℕ)
    {D : Type w} [SmallCategory D] (deg : D → ℕ)
    (hdeg : ∀ {a b : D} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ d, deg d < N) (P : ObjectProperty D) (hP : IsOpenDiagramSubcategory P)
    (X : D ⥤ M) [∀ d, HasColimit (latchingDiagram X d)] (hX : IsReedyCofibrant X) :
    ∃ (_ : HasColimit (P.ι ⋙ X)) (_ : HasColimit X),
      IsCofibrant (colimit (P.ι ⋙ X)) ∧ Cofibration (colimit.pre X P.ι) := by
  have : IsDirect D := ⟨⟨deg, hdeg⟩⟩
  obtain ⟨_, hR⟩ := OpenDiagramSubcategory.isReedyCofibrant P hP X hX
  obtain ⟨hC, hCof⟩ := reedyCofibrant_colimit_bounded h5 N P.FullSubcategory (fun e ↦ deg e.obj)
    (degreeCondition_fullSubcategory P deg hdeg) (fun e ↦ hbound _) (P.ι ⋙ X) hR
  obtain ⟨hX', hpre⟩ := reedyCofibrant_colimit_pre_bounded_outside h5 N D deg hdeg
    P.FullSubcategory P.ι (fun e f ↦ ⟨⟨_, hP f e.property⟩, rfl⟩) (fun d _ ↦ hbound d) X hX hCof
  exact ⟨hC, hX', hCof, hpre⟩

variable {D₁ D₂ : Type w} [SmallCategory D₁] [SmallCategory D₂] (u : D₁ ⥤ D₂)

/-- **Theorem 9.4.2(1)(a)**, bounded comma categories: the pointwise left Kan
extension of a Reedy cofibrant diagram exists and is pointwise cofibrant. Only
CF5(1) is used beyond CF1–CF4. -/
theorem reedyCofibrant_leftKanExtension_bounded (h5 : CoproductCofibrationAxiom.{w} M)
    (deg : D₁ → ℕ)
    (hdeg : ∀ {a b : D₁} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ d₂, ∃ N, ∀ j : CostructuredArrow u d₂, deg j.left < N)
    (X : D₁ ⥤ M) [∀ e, HasColimit (latchingDiagram X e)] (hX : IsReedyCofibrant X) :
    ∃ (_ : u.HasPointwiseLeftKanExtension X),
      ∀ d₂, IsCofibrant ((u.leftKanExtension X).obj d₂) := by
  have key (d₂ : D₂) : ∃ (_ : HasColimit (CostructuredArrow.proj u d₂ ⋙ X)),
      IsCofibrant (colimit (CostructuredArrow.proj u d₂ ⋙ X)) := by
    obtain ⟨_, h⟩ := isReedyCofibrant_comma u deg hdeg X (d₂ := d₂) hX
    obtain ⟨N, hN⟩ := hbound d₂
    exact reedyCofibrant_colimit_bounded h5 N _ (fun j ↦ deg j.left) (hdeg_comma u deg hdeg) hN
      _ h
  have hK : u.HasPointwiseLeftKanExtension X := fun d₂ ↦ (key d₂).fst
  refine ⟨hK, fun d₂ ↦ ?_⟩
  have := (key d₂).snd
  have := cofibration_of_isIso (u.leftKanExtensionObjIsoColimit X d₂).inv
  exact cofibrant_target (u.leftKanExtensionObjIsoColimit X d₂).inv

/-- **Theorem 9.4.2(1)(b)**, bounded comma categories: the left Kan extension of a
Reedy cofibration is a pointwise cofibration. Only CF5(1) is used. -/
theorem reedyCofibration_pointwiseLeftKanMap_bounded (h5 : CoproductCofibrationAxiom.{w} M)
    (deg : D₁ → ℕ)
    (hdeg : ∀ {a b : D₁} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ d₂, ∃ N, ∀ j : CostructuredArrow u d₂, deg j.left < N)
    {X Y : D₁ ⥤ M} [∀ e, HasColimit (latchingDiagram X e)] [∀ e, HasColimit (latchingDiagram Y e)]
    {f : X ⟶ Y} (hf : IsReedyCofibration f) :
    ∃ (_ : u.HasPointwiseLeftKanExtension X) (_ : u.HasPointwiseLeftKanExtension Y),
      ∀ d₂, Cofibration ((pointwiseLeftKanMap u f).app d₂) := by
  obtain ⟨hKX, hX⟩ := reedyCofibrant_leftKanExtension_bounded u h5 deg hdeg hbound X hf.1
  obtain ⟨hKY, hY⟩ := reedyCofibrant_leftKanExtension_bounded u h5 deg hdeg hbound Y hf.2.1
  refine ⟨hKX, hKY, fun d₂ ↦ ?_⟩
  obtain ⟨_, _, hComma⟩ := isReedyCofibration_comma u deg hdeg (d₂ := d₂) hf
  obtain ⟨N, hN⟩ := hbound d₂
  obtain ⟨_, _, hc⟩ := reedyCofibration_colimMap_bounded h5 N _ (fun j ↦ deg j.left)
    (hdeg_comma u deg hdeg) hN _ _ _ hComma
  rw [pointwiseLeftKanMap_app]
  have := hX d₂
  have := hY d₂
  have := cofibration_of_isIso (u.leftKanExtensionObjIsoColimit X d₂).hom
  have := cofibration_of_isIso (u.leftKanExtensionObjIsoColimit Y d₂).hom
  have := cofibrant_target (u.leftKanExtensionObjIsoColimit Y d₂).hom
  have := cofibration_of_isIso (u.leftKanExtensionObjIsoColimit Y d₂).inv
  infer_instance

/-- **Theorem 9.4.2(1)(c)**, bounded comma categories: the left Kan extension of a
levelwise weak equivalence of Reedy cofibrant diagrams is a pointwise weak
equivalence. Only CF5 is used. -/
theorem reedyCofibrant_pointwiseLeftKanMap_weakEquivalence_bounded
    (h5 : CoproductCofibrationAxiom.{w} M) (h5t : TrivialCoproductAxiom.{w} M)
    (deg : D₁ → ℕ)
    (hdeg : ∀ {a b : D₁} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ d₂, ∃ N, ∀ j : CostructuredArrow u d₂, deg j.left < N)
    {X Y : D₁ ⥤ M} [∀ e, HasColimit (latchingDiagram X e)] [∀ e, HasColimit (latchingDiagram Y e)]
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hw : ∀ e, WeakEquivalence (f.app e)) :
    ∃ (_ : u.HasPointwiseLeftKanExtension X) (_ : u.HasPointwiseLeftKanExtension Y),
      ∀ d₂, WeakEquivalence ((pointwiseLeftKanMap u f).app d₂) := by
  obtain ⟨hKX, _⟩ := reedyCofibrant_leftKanExtension_bounded u h5 deg hdeg hbound X hX
  obtain ⟨hKY, _⟩ := reedyCofibrant_leftKanExtension_bounded u h5 deg hdeg hbound Y hY
  refine ⟨hKX, hKY, fun d₂ ↦ ?_⟩
  obtain ⟨_, hX'⟩ := isReedyCofibrant_comma u deg hdeg X (d₂ := d₂) hX
  obtain ⟨_, hY'⟩ := isReedyCofibrant_comma u deg hdeg Y (d₂ := d₂) hY
  obtain ⟨N, hN⟩ := hbound d₂
  obtain ⟨_, _, hc⟩ := reedyCofibrant_colimMap_weakEquivalence_bounded h5 h5t N _
    (fun j ↦ deg j.left) (hdeg_comma u deg hdeg) hN _ _
    (Functor.whiskerLeft (CostructuredArrow.proj u d₂) f) hX' hY' (fun j ↦ hw j.left)
  rw [pointwiseLeftKanMap_app]
  have := weakEquivalence_of_isIso (u.leftKanExtensionObjIsoColimit X d₂).hom
  have := weakEquivalence_of_isIso (u.leftKanExtensionObjIsoColimit Y d₂).inv
  infer_instance

variable [IsDirect D₂]

/-- The boundary colimit of Theorem 9.4.3(1)(a), bounded comma categories. -/
theorem reedyCofibrant_kanBoundary_colimit_bounded (h5 : CoproductCofibrationAxiom.{w} M)
    (deg : D₁ → ℕ)
    (hdeg : ∀ {a b : D₁} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ d₂, ∃ N, ∀ j : CostructuredArrow u d₂, deg j.left < N)
    (d : D₂) (X : D₁ ⥤ M) [∀ e, HasColimit (latchingDiagram X e)] (hX : IsReedyCofibrant X) :
    ∃ (_ : HasColimit ((kanBoundary u d).ι ⋙ CostructuredArrow.proj u d ⋙ X))
      (_ : HasColimit (CostructuredArrow.proj u d ⋙ X)),
      IsCofibrant (colimit ((kanBoundary u d).ι ⋙ CostructuredArrow.proj u d ⋙ X)) ∧
        Cofibration (colimit.pre (CostructuredArrow.proj u d ⋙ X) (kanBoundary u d).ι) := by
  obtain ⟨_, hX'⟩ := isReedyCofibrant_comma u deg hdeg X (d₂ := d) hX
  obtain ⟨N, hN⟩ := hbound d
  exact reedyCofibrant_colimit_open_bounded h5 N (fun j ↦ deg j.left) (hdeg_comma u deg hdeg) hN
    (kanBoundary u d) (kanBoundary_isOpen u d) (CostructuredArrow.proj u d ⋙ X) hX'

/-- **Theorem 9.4.3(1)(a)**, bounded comma categories: the left Kan extension of a
Reedy cofibrant diagram is Reedy cofibrant. Only CF5(1) is used beyond CF1–CF4. -/
theorem reedyCofibrant_leftKanExtension_reedy_bounded (h5 : CoproductCofibrationAxiom.{w} M)
    (deg : D₁ → ℕ)
    (hdeg : ∀ {a b : D₁} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ d₂, ∃ N, ∀ j : CostructuredArrow u d₂, deg j.left < N)
    (X : D₁ ⥤ M) [∀ e, HasColimit (latchingDiagram X e)] (hX : IsReedyCofibrant X) :
    ∃ (_ : u.HasPointwiseLeftKanExtension X)
      (_ : ∀ d, HasColimit (latchingDiagram (u.leftKanExtension X) d)),
      IsReedyCofibrant (u.leftKanExtension X) := by
  obtain ⟨hK, _⟩ := reedyCofibrant_leftKanExtension_bounded u h5 deg hdeg hbound X hX
  have hB := fun d ↦ reedyCofibrant_kanBoundary_colimit_bounded u h5 deg hdeg hbound d X hX
  let hL (d : D₂) : HasColimit (latchingDiagram (u.leftKanExtension X) d) := by
    have := (hB d).choose
    exact ⟨⟨⟨kanBoundaryCocone u X d, isColimitKanBoundaryCocone u X d⟩⟩⟩
  refine ⟨hK, hL, fun d ↦ ?_⟩
  obtain ⟨hBC, hCC, hBCof, hpre⟩ := hB d
  let e : colimit ((kanBoundary u d).ι ⋙ CostructuredArrow.proj u d ⋙ X) ≅
      latchingObj (u.leftKanExtension X) d :=
    (isColimitKanBoundaryCocone u X d).coconePointUniqueUpToIso
    (colimit.isColimit (latchingDiagram (u.leftKanExtension X) d))
  have := cofibration_of_isIso e.hom
  have hLC : IsCofibrant (latchingObj (u.leftKanExtension X) d) := cofibrant_target e.hom
  refine ⟨hLC, ?_⟩
  have hInv := cofibration_of_isIso e.inv
  have : IsCofibrant (colimit (CostructuredArrow.proj u d ⋙ X)) :=
    cofibrant_target (colimit.pre (CostructuredArrow.proj u d ⋙ X) (kanBoundary u d).ι)
  have hObjInv : Cofibration (u.leftKanExtensionObjIsoColimit X d).inv := cofibration_of_isIso _
  have hc : Cofibration ((isColimitKanBoundaryCocone u X d).desc
      (latchingCocone (u.leftKanExtension X) d)) := by
    rw [kanBoundaryCocone_desc_latchingCocone]
    exact ⟨(cofibrations M).comp_mem _ _ hpre.mem hObjInv.mem⟩
  have he : e.inv ≫ (isColimitKanBoundaryCocone u X d).desc
      (latchingCocone (u.leftKanExtension X) d) = latchingMap (u.leftKanExtension X) d :=
    IsColimit.coconePointUniqueUpToIso_inv_desc _ _
  rw [← he]
  exact ⟨(cofibrations M).comp_mem _ _ hInv.mem hc.mem⟩

/-- **Theorem 9.4.3(1)(b)**, bounded comma categories: the left Kan extension of a
Reedy cofibration is a Reedy cofibration. Only CF5(1) is used beyond CF1–CF4. -/
theorem reedyCofibration_pointwiseLeftKanMap_reedy_bounded
    (h5 : CoproductCofibrationAxiom.{w} M) (deg : D₁ → ℕ)
    (hdeg : ∀ {a b : D₁} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ d₂, ∃ N, ∀ j : CostructuredArrow u d₂, deg j.left < N)
    {X Y : D₁ ⥤ M} [∀ e, HasColimit (latchingDiagram X e)]
    [∀ e, HasColimit (latchingDiagram Y e)] {f : X ⟶ Y} (hf : IsReedyCofibration f) :
    ∃ (_ : u.HasPointwiseLeftKanExtension X) (_ : u.HasPointwiseLeftKanExtension Y)
      (_ : ∀ d, HasColimit (latchingDiagram (u.leftKanExtension X) d))
      (_ : ∀ d, HasColimit (latchingDiagram (u.leftKanExtension Y) d)),
      IsReedyCofibration (pointwiseLeftKanMap u f) := by
  obtain ⟨hKX, hLX, hX⟩ := reedyCofibrant_leftKanExtension_reedy_bounded u h5 deg hdeg hbound X hf.1
  obtain ⟨hKY, hLY, hY⟩ :=
    reedyCofibrant_leftKanExtension_reedy_bounded u h5 deg hdeg hbound Y hf.2.1
  refine ⟨hKX, hKY, hLX, hLY, hX, hY, fun d ↦ ?_⟩
  have : IsDirect (CostructuredArrow u d) := ⟨⟨_, hdeg_comma u deg hdeg⟩⟩
  obtain ⟨N, hN⟩ := hbound d
  obtain ⟨_, _, hComma⟩ := isReedyCofibration_comma u deg hdeg (d₂ := d) hf
  obtain ⟨_, _, hBX, hpreX⟩ := reedyCofibrant_kanBoundary_colimit_bounded u h5 deg hdeg hbound d
    X hf.1
  obtain ⟨_, _, hBY, hpreY⟩ := reedyCofibrant_kanBoundary_colimit_bounded u h5 deg hdeg hbound d
    Y hf.2.1
  obtain ⟨_, _, hBf⟩ := OpenDiagramSubcategory.isReedyCofibration (kanBoundary u d)
    (kanBoundary_isOpen u d) hComma
  obtain ⟨_, _, hOld⟩ := reedyCofibration_colimMap_bounded h5 N (kanBoundary u d).FullSubcategory
    (fun e ↦ deg e.obj.left)
    (degreeCondition_fullSubcategory (kanBoundary u d) _ (hdeg_comma u deg hdeg))
    (fun e ↦ hN _) _ _ _ hBf
  obtain ⟨_, _, hpo, -, hrel⟩ := reedyCofibration_relativeColimMap_bounded_outside h5 N
    (CostructuredArrow u d) (fun j ↦ deg j.left) (hdeg_comma u deg hdeg)
    (kanBoundary u d).FullSubcategory (kanBoundary u d).ι
    (fun e g ↦ ⟨⟨_, kanBoundary_isOpen u d g e.property⟩, rfl⟩) (fun j _ ↦ hN j) _ hComma
    hBX hBY hOld
  let g := Functor.whiskerLeft (CostructuredArrow.proj u d) f
  let a := colimit.pre (CostructuredArrow.proj u d ⋙ X) (kanBoundary u d).ι
  let b := colimMap (Functor.whiskerLeft (kanBoundary u d).ι g)
  let eX := kanLatchingIso u X d
  let eY := kanLatchingIso u Y d
  let oX := u.leftKanExtensionObjIsoColimit X d
  let oY := u.leftKanExtensionObjIsoColimit Y d
  let c := relativeColimMap (kanBoundary u d).ι g ≫ oY.inv
  have hQ : IsPushout (latchingMap (u.leftKanExtension X) d)
      (latchingObjMap (pointwiseLeftKanMap u f) d)
      (oX.hom ≫ pushout.inl a b) (eY.inv ≫ pushout.inr a b) := by
    exact (IsPushout.of_hasPushout a b).of_iso eX oX.symm eY (Iso.refl _)
      (kanLatchingIso_hom_latchingMap u X d).symm
      (kanLatchingIso_naturality u d f).symm (by simp [oX]) (by simp [eY])
  have : IsCofibrant (colimit (CostructuredArrow.proj u d ⋙ Y)) :=
    cofibrant_target (colimit.pre (CostructuredArrow.proj u d ⋙ Y) (kanBoundary u d).ι)
  have hOI : Cofibration oY.inv := cofibration_of_isIso _
  have hc : Cofibration c := ⟨(cofibrations M).comp_mem _ _ hrel.mem hOI.mem⟩
  refine ⟨_, _, _, c, hQ, ?_, ?_, hc⟩
  · change (oX.hom ≫ pushout.inl a b) ≫
      (relativeColimMap (kanBoundary u d).ι g ≫ oY.inv) = _
    rw [Category.assoc, inl_relativeColimMap_assoc]
    exact (pointwiseLeftKanMap_app u f d).symm
  · change (eY.inv ≫ pushout.inr a b) ≫
      (relativeColimMap (kanBoundary u d).ι g ≫ oY.inv) = _
    rw [Category.assoc, inr_relativeColimMap_assoc, ← kanLatchingIso_hom_latchingMap u Y d]
    exact eY.inv_hom_id_assoc _

end ABCCofibrations
