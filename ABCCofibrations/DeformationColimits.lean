/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ReedyBoundedKan
public import ABCCofibrations.ReedyBoundedFactorization

/-! # Colimits over deformation retracts (a generalized Lemma K)

Let `F` be a small direct category of bounded degree and `F' ⊆ F` an open full
subcategory. Suppose `F` deforms onto `F'`: there are functors `G : F ⥤ F` and
`H : F ⥤ F'` with `H` restricting to the identity of `F'` (up to an isomorphism
`θ`), and natural transformations

  `𝟭 ⟶ G ⟵ H ⋙ ι`.

If a Reedy cofibrant `Y : F ⥤ M` inverts the components of both transformations,
then `colim_{F'} Y ⟶ colim_F Y` is a weak equivalence
(`weakEquivalence_colimit_pre_of_deformation`). Lemma K is the case `F' = {e}`.

The proof is that of Lemma K (`ContractibleColimits.lean`), with the constant
diagram at `Y e` replaced by `H ⋙ Y|F'`. It uses CF1–CF4, CF5, and two out of six
for the weak equivalences, which holds in the saturated structure
(`SaturatedStructure.lean`). CF6 is not used.

This is step 1 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

/-- **Deformation lemma.** Over a bounded direct category deforming onto an open
full subcategory `F'`, the colimit over `F'` of a Reedy cofibrant diagram inverting
the deformation is weakly equivalent to the colimit over `F`. Only CF5 and two
out of six are used beyond CF1–CF4. -/
theorem weakEquivalence_colimit_pre_of_deformation (h5 : CoproductCofibrationAxiom.{w} M)
    (h5t : TrivialCoproductAxiom.{w} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (N : ℕ) {F : Type w} [SmallCategory F] (deg : F → ℕ)
    (hdeg : ∀ {a b : F} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hbound : ∀ x, deg x < N) (P : ObjectProperty F) (hP : IsOpenDiagramSubcategory P)
    (G : F ⥤ F) (H : F ⥤ P.FullSubcategory) (θ : P.ι ⋙ H ≅ 𝟭 _)
    (α : 𝟭 F ⟶ G) (γ : H ⋙ P.ι ⟶ G)
    (Y : F ⥤ M) [∀ x, HasColimit (latchingDiagram Y x)] (hY : IsReedyCofibrant Y)
    (hα : ∀ x, WeakEquivalence (Y.map (α.app x)))
    (hγ : ∀ x, WeakEquivalence (Y.map (γ.app x))) :
    ∃ (_ : HasColimit (P.ι ⋙ Y)) (_ : HasColimit Y), WeakEquivalence (colimit.pre Y P.ι) := by
  have hcof : ReedyCofibrationsArePointwise F M :=
    reedyCofibrationsArePointwise_bounded h5 N deg hdeg hbound
  have hdegP : ∀ {a b : P.FullSubcategory} (f : a ⟶ b),
      deg a.obj < deg b.obj ∨ ∃ h : a = b, f = eqToHom h :=
    fun f ↦ degreeCondition_fullSubcategory P deg hdeg f
  have hboundP : ∀ x : P.FullSubcategory, deg x.obj < N := fun x ↦ hbound _
  let Y' := P.ι ⋙ Y
  obtain ⟨_, hY'⟩ := OpenDiagramSubcategory.isReedyCofibrant P hP Y hY
  -- Step 1: a Reedy cofibrant replacement `q : Q ⟶ H ⋙ Y'`.
  obtain ⟨Q, _, iQ, q, hiQ, hq, -⟩ := reedy_factorization_bounded h5 N F deg hdeg hbound
    (⊥_ (ReedyDiagram F M) : F ⥤ M) (H ⋙ Y') ReedyDiagram.isReedyCofibrant_initial
    (initial.to ((H ⋙ Y' : F ⥤ M) : ReedyDiagram F M))
  have hQ := hiQ.2.1
  -- Step 2: factor `[Yα, Yγ ∘ q] : Y ⊔ Q ⟶ G ⋙ Y`, with the coproduct a pushout over `⊥`.
  let ιY : (⊥_ (ReedyDiagram F M) : F ⥤ M) ⟶ Y := initial.to (Y : ReedyDiagram F M)
  let ιQ : (⊥_ (ReedyDiagram F M) : F ⥤ M) ⟶ Q := initial.to (Q : ReedyDiagram F M)
  obtain ⟨_, _, hιY⟩ := (ReedyDiagram.cofibration_iff _).1
    (ReedyDiagram.isCofibrant_of_isReedyCofibrant (X := (Y : ReedyDiagram F M)) hY)
  have : HasPushout ιY ιQ := hasPushout_of_pointwise ιY ιQ (hasPushout_app_of hcof ιQ hιY hQ)
  obtain ⟨_, hinr⟩ := IsReedyCofibration.isPushout_of (B := Y) (C := Q) hcof
    (IsPushout.of_hasPushout ιY ιQ) hιY hQ
  let φα : Y ⟶ G ⋙ Y := Functor.whiskerRight α Y
  let φγ : Q ⟶ G ⋙ Y := q ≫ Functor.whiskerRight γ Y
  have hcond : ιY ≫ φα = ιQ ≫ φγ := by ext
  obtain ⟨W, _, i, wmap, hi, hw, hfac⟩ := reedy_factorization_bounded h5 N F deg hdeg hbound
    (pushout ιY ιQ) (G ⋙ Y) hinr.2.1 (pushout.desc φα φγ hcond)
  have hW := hi.2.1
  let a : Y ⟶ W := pushout.inl ιY ιQ ≫ i
  let b : Q ⟶ W := pushout.inr ιY ιQ ≫ i
  have haw (x : F) : a.app x ≫ wmap.app x = Y.map (α.app x) := by
    rw [← NatTrans.comp_app, Category.assoc, hfac, pushout.inl_desc]
    rfl
  have hbw (x : F) : b.app x ≫ wmap.app x = q.app x ≫ Y.map (γ.app x) := by
    rw [← NatTrans.comp_app, Category.assoc, hfac, pushout.inr_desc]
    rfl
  have ha (x : F) : WeakEquivalence (a.app x) := by
    have := hw x
    have := hα x
    exact weakEquivalence_of_postcomp_of_fac (haw x)
  have hb (x : F) : WeakEquivalence (b.app x) := by
    have := hw x
    have := hγ x
    have := hq x
    have : WeakEquivalence (q.app x ≫ Y.map (γ.app x)) := inferInstance
    exact weakEquivalence_of_postcomp_of_fac (hbw x)
  -- Step 3: colimits and the comparison maps.
  obtain ⟨_, _, hwa⟩ := reedyCofibrant_colimMap_weakEquivalence_bounded h5 h5t N F deg hdeg hbound
    Y W a hY hW ha
  obtain ⟨_, _, hwb⟩ := reedyCofibrant_colimMap_weakEquivalence_bounded h5 h5t N F deg hdeg hbound
    Q W b hQ hW hb
  obtain ⟨_, -⟩ := reedyCofibrant_colimit_bounded h5 N P.FullSubcategory (fun x ↦ deg x.obj)
    hdegP hboundP Y' hY'
  refine ⟨inferInstance, inferInstance, ?_⟩
  let ρ : colimit W ⟶ colimit Y :=
    colimit.desc W ⟨colimit Y, wmap ≫ Functor.whiskerLeft G (colimit.cocone Y).ι⟩
  let κ : colimit Q ⟶ colimit Y' :=
    colimit.desc Q ⟨colimit Y', q ≫ Functor.whiskerLeft H (colimit.cocone Y').ι⟩
  have hρa : colimMap a ≫ ρ = 𝟙 _ := by
    apply colimit.hom_ext
    intro x
    simp only [ι_colimMap_assoc, colimit.ι_desc, Category.comp_id, ρ]
    change a.app x ≫ wmap.app x ≫ colimit.ι Y (G.obj x) = colimit.ι Y x
    rw [← Category.assoc, haw]
    exact colimit.w Y (α.app x)
  have hρb : colimMap b ≫ ρ = κ ≫ colimit.pre Y P.ι := by
    apply colimit.hom_ext
    intro x
    simp only [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc, ρ, κ]
    change b.app x ≫ wmap.app x ≫ colimit.ι Y (G.obj x) =
      (q.app x ≫ colimit.ι Y' (H.obj x)) ≫ colimit.pre Y P.ι
    rw [← Category.assoc, hbw, Category.assoc, Category.assoc, colimit.ι_pre]
    exact congrArg (q.app x ≫ ·) (colimit.w Y (γ.app x))
  -- Step 4: two out of three.
  have hρ : WeakEquivalence ρ := by
    have : WeakEquivalence (colimMap a ≫ ρ) := by
      rw [hρa]
      exact weakEquivalence_of_isIso _
    exact weakEquivalence_of_precomp (colimMap a) ρ
  have hκpre : WeakEquivalence (κ ≫ colimit.pre Y P.ι) := by
    rw [← hρb]
    infer_instance
  -- Step 5: two out of six, through the restriction of `Q` to `F'`.
  obtain ⟨_, hQ'⟩ := OpenDiagramSubcategory.isReedyCofibrant P hP Q hQ
  let ψ : P.ι ⋙ Q ⟶ Y' :=
    Functor.whiskerLeft P.ι q ≫ Functor.whiskerRight θ.hom Y'
  have hψ (x : P.FullSubcategory) : WeakEquivalence (ψ.app x) := by
    have := hq x.obj
    have : WeakEquivalence (Y'.map (θ.hom.app x)) := weakEquivalence_of_isIso _
    change WeakEquivalence (q.app x.obj ≫ Y'.map (θ.hom.app x))
    infer_instance
  obtain ⟨_, _, hwψ⟩ := reedyCofibrant_colimMap_weakEquivalence_bounded h5 h5t N P.FullSubcategory
    (fun x ↦ deg x.obj) hdegP hboundP (P.ι ⋙ Q) Y' ψ hQ' hY' hψ
  have hpreκ : colimit.pre Q P.ι ≫ κ = colimMap ψ := by
    apply colimit.hom_ext
    intro x
    rw [colimit.ι_pre_assoc, ι_colimMap]
    simp only [colimit.ι_desc, κ]
    change q.app x.obj ≫ colimit.ι Y' (H.obj x.obj) =
      (q.app x.obj ≫ Y'.map (θ.hom.app x)) ≫ colimit.ι Y' x
    rw [Category.assoc]
    exact congrArg (q.app x.obj ≫ ·) (colimit.w Y' (θ.hom.app x)).symm
  have : WeakEquivalence (colimit.pre Q P.ι ≫ κ) := by
    rw [hpreκ]
    exact hwψ
  exact h26 _ _ _ this hκpre

end ABCCofibrations
