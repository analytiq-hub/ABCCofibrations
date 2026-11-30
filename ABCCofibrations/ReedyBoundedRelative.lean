/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ReedyRelativeBounded
public import ABCCofibrations.ReedyLayerMaps
public import ABCCofibrations.PushoutComposition
public import ABCCofibrations.ReedyBoundedPointwise

/-! # Relative colimit maps with bounded complementary degrees

Theorem 9.4.1(1)(b) when only the degrees outside the open source are bounded,
using CF5(1) but not CF6: for a Reedy cofibration `f : X ⟶ Y` and a fully
faithful open `i : E ⥤ D`, the relative comparison
`colim X ⊔_{colim (i ⋙ X)} colim (i ⋙ Y) ⟶ colim Y` is a cofibration.

The proof follows `reedyCofibrant_colimit_pre_bounded_outside`: by induction on
the bound, the objects of maximal degree outside the source form one layer,
attached by `ReedyLayer.cofibration_step`, and the two relative comparisons are
composed by Lemma 9.3.3 (`cofibration_comparison_comp`).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w z v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- A Reedy cofibration induces a cofibration of latching objects at any object
whose degree is bounded, using CF5(1) only. -/
theorem cofibration_latchingObjMap_of_bounded (h5 : CoproductCofibrationAxiom.{w} M)
    {D : Type w} [SmallCategory D] (deg : D → ℕ)
    (hdeg : ∀ {a b : D} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    {X Y : D ⥤ M} [∀ d, HasColimit (latchingDiagram X d)] [∀ d, HasColimit (latchingDiagram Y d)]
    {f : X ⟶ Y} (hf : IsReedyCofibration f) (d : D) :
    Cofibration (latchingObjMap f d) := by
  obtain ⟨hXL, hYL, hfL⟩ := isReedyCofibration_latching deg hdeg hf (d := d)
  have hb (j : LatchingCategory d) : deg j.obj.left < deg d := by
    rcases hdeg j.obj.hom with h | ⟨h, _⟩
    · exact h
    · exact absurd h j.property
  obtain ⟨_, _, hL⟩ := reedyCofibration_colimMap_bounded h5 (deg d) (LatchingCategory d)
    (fun j ↦ deg j.obj.left) (fun g ↦ hdeg_latching deg hdeg d g) hb _ _ _ hfL
  exact hL

/-- **Theorem 9.4.1(1)(b)**, bounded outside the source: relative colimit maps of
Reedy cofibrations are cofibrations, using CF5(1) only. -/
theorem reedyCofibration_relativeColimMap_bounded_outside
    (h5 : CoproductCofibrationAxiom.{w} M) (N : ℕ) :
    ∀ (D : Type w) [SmallCategory D] (deg : D → ℕ),
      (∀ {a b : D} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h) →
      ∀ (E : Type z) [SmallCategory E] (i : E ⥤ D) [i.Full] [i.Faithful],
        (∀ {a : D} (e : E), (a ⟶ i.obj e) → ∃ e', i.obj e' = a) →
        (∀ d, (∀ e, i.obj e ≠ d) → deg d < N) →
        ∀ {X Y : D ⥤ M} [∀ d, HasColimit (latchingDiagram X d)]
          [∀ d, HasColimit (latchingDiagram Y d)] [HasColimit (i ⋙ X)] [HasColimit (i ⋙ Y)]
          (f : X ⟶ Y), IsReedyCofibration f →
          IsCofibrant (colimit (i ⋙ X)) → IsCofibrant (colimit (i ⋙ Y)) →
          Cofibration (colimMap (Functor.whiskerLeft i f)) →
          ∃ (_ : HasColimit X) (_ : HasColimit Y)
            (_ : HasPushout (colimit.pre X i) (colimMap (Functor.whiskerLeft i f))),
            Cofibration (colimMap f) ∧ Cofibration (relativeColimMap i f) := by
  induction N with
  | zero =>
    intro D _ deg hdeg E _ i _ _ hopen hbound X Y _ _ _ _ f hf hCX hCY hOld
    classical
    have : i.EssSurj := ⟨fun d ↦ by
      have hd : ∃ e, i.obj e = d := by
        by_contra h
        exact Nat.not_lt_zero _ (hbound d (by simpa using h))
      obtain ⟨e, he⟩ := hd
      exact ⟨e, ⟨eqToIso he⟩⟩⟩
    have : i.IsEquivalence := { }
    have : i.Final := Functor.final_of_isRightAdjoint i
    have : HasColimit X := Functor.Final.hasColimit_of_comp i
    have : HasColimit Y := Functor.Final.hasColimit_of_comp i
    have := cofibration_of_isIso (colimit.pre X i)
    have : HasPushout (colimit.pre X i) (colimMap (Functor.whiskerLeft i f)) := hasPushout _ _
    refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · have : IsCofibrant (colimit X) := cofibrant_target (colimit.pre X i)
      have := cofibration_of_isIso (inv (colimit.pre X i))
      have := cofibration_of_isIso (colimit.pre Y i)
      rw [colimMap_eq_inv_pre_comp i f]
      infer_instance
    · have hP := IsPushout.of_hasPushout (colimit.pre X i) (colimMap (Functor.whiskerLeft i f))
      have : IsIso (pushout.inr (colimit.pre X i) (colimMap (Functor.whiskerLeft i f))) :=
        hP.isIso_inr_of_isIso
      have : IsIso (relativeColimMap i f) := by
        have h := inr_relativeColimMap i f
        have : IsIso (pushout.inr (colimit.pre X i) (colimMap (Functor.whiskerLeft i f)) ≫
            relativeColimMap i f) := by rw [h]; infer_instance
        exact IsIso.of_isIso_comp_left
          (pushout.inr (colimit.pre X i) (colimMap (Functor.whiskerLeft i f))) _
      have : Cofibration (pushout.inr (colimit.pre X i) (colimMap (Functor.whiskerLeft i f))) :=
        cofibration_of_isIso _
      have : IsCofibrant (pushout (colimit.pre X i) (colimMap (Functor.whiskerLeft i f))) :=
        cofibrant_target (pushout.inr (colimit.pre X i) (colimMap (Functor.whiskerLeft i f)))
      exact cofibration_of_isIso _
  | succ N ih =>
    intro D _ deg hdeg E _ i _ _ hopen hbound X Y _ _ _ _ f hf hCX hCY hOld
    classical
    have hmono : ∀ {a b : D}, (a ⟶ b) → deg a ≤ deg b := by
      intro a b g
      rcases hdeg g with h | ⟨h, _⟩
      · exact h.le
      · exact (congrArg deg h).le
    let R : ObjectProperty D := fun d ↦ (∃ e, i.obj e = d) ∨ deg d < N
    have hRopen : IsOpenDiagramSubcategory R := by
      intro a b g hb
      rcases hb with ⟨e, he⟩ | hb
      · obtain ⟨e', he'⟩ := hopen e (g ≫ eqToHom he.symm)
        exact Or.inl ⟨e', he'⟩
      · exact Or.inr (lt_of_le_of_lt (hmono g) hb)
    let i' : E ⥤ R.FullSubcategory := R.lift i (fun e ↦ Or.inl ⟨e, rfl⟩)
    have hopen' : ∀ {a : R.FullSubcategory} (e : E), (a ⟶ i'.obj e) →
        ∃ e', i'.obj e' = a := by
      intro a e g
      obtain ⟨e', he'⟩ := hopen e g.hom
      exact ⟨e', ObjectProperty.FullSubcategory.ext he'⟩
    have hbound' (d : R.FullSubcategory) (hd : ∀ e, i'.obj e ≠ d) : deg d.obj < N := by
      rcases d.property with ⟨e, he⟩ | hb
      · exact False.elim (hd e (ObjectProperty.FullSubcategory.ext he))
      · exact hb
    obtain ⟨_, _, hRf⟩ := OpenDiagramSubcategory.isReedyCofibration R hRopen hf
    have : HasColimit (i' ⋙ R.ι ⋙ X) := ‹HasColimit (i ⋙ X)›
    have : HasColimit (i' ⋙ R.ι ⋙ Y) := ‹HasColimit (i ⋙ Y)›
    have hCX' : IsCofibrant (colimit (i' ⋙ R.ι ⋙ X)) := hCX
    have hCY' : IsCofibrant (colimit (i' ⋙ R.ι ⋙ Y)) := hCY
    have hOld' : Cofibration (colimMap (Functor.whiskerLeft i' (Functor.whiskerLeft R.ι f))) :=
      hOld
    obtain ⟨_, _, _, hRmap, hRrel⟩ := ih R.FullSubcategory (fun e ↦ deg e.obj)
      (degreeCondition_fullSubcategory R deg hdeg) E i' hopen' hbound'
      (Functor.whiskerLeft R.ι f) hRf hCX' hCY' hOld'
    -- The restriction cofibrations into the colimits over `R`.
    obtain ⟨_, hpreRX⟩ := reedyCofibrant_colimit_pre_bounded_outside h5 N R.FullSubcategory
      (fun e ↦ deg e.obj) (degreeCondition_fullSubcategory R deg hdeg) E i' hopen' hbound'
      (R.ι ⋙ X) hRf.1 hCX'
    obtain ⟨_, hpreRY⟩ := reedyCofibrant_colimit_pre_bounded_outside h5 N R.FullSubcategory
      (fun e ↦ deg e.obj) (degreeCondition_fullSubcategory R deg hdeg) E i' hopen' hbound'
      (R.ι ⋙ Y) hRf.2.1 hCY'
    have hRCX : IsCofibrant (colimit (R.ι ⋙ X)) := cofibrant_target (colimit.pre (R.ι ⋙ X) i')
    have hRCY : IsCofibrant (colimit (R.ι ⋙ Y)) := cofibrant_target (colimit.pre (R.ι ⋙ Y) i')
    -- The last layer.
    have hmax : ∀ d, ¬ R d → ∀ e (g : d ⟶ e), ∃ h : d = e, g = eqToHom h := by
      intro d hd e g
      rcases hdeg g with h | h
      · have hdN : ¬ deg d < N := fun hb ↦ hd (Or.inr hb)
        have heout : ∀ a, i.obj a ≠ e := by
          intro a he
          obtain ⟨a', ha'⟩ := hopen a (g ≫ eqToHom he.symm)
          exact hd (Or.inl ⟨a', ha'⟩)
        have he := hbound e heout
        omega
      · exact h
    have hLf (d : ReedyLayer.Objects R) : Cofibration (latchingObjMap f d.val) :=
      cofibration_latchingObjMap_of_bounded h5 deg hdeg hf d.val
    have hboundR (d : D) (hd : ∀ e : R.FullSubcategory, R.ι.obj e ≠ d) : deg d < N + 1 := by
      by_cases h : R d
      · exact absurd rfl (hd ⟨d, h⟩)
      · obtain ⟨h₁, h₂⟩ := not_or.1 (show ¬ ((∃ e, i.obj e = d) ∨ deg d < N) from h)
        have := hbound d (fun e he ↦ h₁ ⟨e, he⟩)
        omega
    obtain ⟨hColX, hpreX⟩ := reedyCofibrant_colimit_pre_bounded_outside h5 (N + 1) D deg hdeg
      R.FullSubcategory R.ι (fun e g ↦ ⟨⟨_, hRopen g e.property⟩, rfl⟩) hboundR X hf.1 hRCX
    obtain ⟨hColY, -⟩ := reedyCofibrant_colimit_pre_bounded_outside h5 (N + 1) D deg hdeg
      R.FullSubcategory R.ι (fun e g ↦ ⟨⟨_, hRopen g e.property⟩, rfl⟩) hboundR Y hf.2.1 hRCY
    obtain ⟨_, hmap, hrel₂⟩ := ReedyLayer.cofibration_step R hmax f h5 hf hRCX hRCY hLf hRmap
    have hcompX : colimit.pre (R.ι ⋙ X) i' ≫ colimit.pre X R.ι = colimit.pre X i := by
      apply colimit.hom_ext
      intro e
      rw [colimit.ι_pre_assoc, colimit.ι_pre]
      exact (colimit.ι_pre _ i e).symm
    have hcompY : colimit.pre (R.ι ⋙ Y) i' ≫ colimit.pre Y R.ι = colimit.pre Y i := by
      apply colimit.hom_ext
      intro e
      rw [colimit.ι_pre_assoc, colimit.ι_pre]
      exact (colimit.ι_pre _ i e).symm
    have : Cofibration (colimit.pre X i) := by
      rw [← hcompX]
      infer_instance
    have hpo : HasPushout (colimit.pre X i) (colimMap (Functor.whiskerLeft i f)) := hasPushout _ _
    refine ⟨hColX, hColY, hpo, hmap, ?_⟩
    have h₀₂ : IsPushout (colimit.pre (R.ι ⋙ X) i' ≫ colimit.pre X R.ι)
        (colimMap (Functor.whiskerLeft i f))
        (pushout.inl (colimit.pre X i) (colimMap (Functor.whiskerLeft i f)))
        (pushout.inr (colimit.pre X i) (colimMap (Functor.whiskerLeft i f))) := by
      rw [hcompX]
      exact IsPushout.of_hasPushout _ _
    exact cofibration_comparison_comp (colimit_pre_colimMap i' (Functor.whiskerLeft R.ι f))
      (IsPushout.of_hasPushout _ _) (IsPushout.of_hasPushout _ _) h₀₂
      (relativeColimMap i' (Functor.whiskerLeft R.ι f)) (inl_relativeColimMap _ _)
      (inr_relativeColimMap _ _)
      (relativeColimMap R.ι f) (inl_relativeColimMap _ _) (inr_relativeColimMap _ _)
      (relativeColimMap i f) (inl_relativeColimMap _ _)
      (by rw [inr_relativeColimMap, hcompY])

end ABCCofibrations
