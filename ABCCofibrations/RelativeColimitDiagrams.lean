/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedApproximation

/-! # Diagrams with a relative colimit (Lemma 9.6.2′(a), CF1–CF3)

Let `u : D₁ ⥤ D₂` be a functor of small categories and `M` a precofibration
category. The paper's `M^{D₁}_{colim u}` is the full subcategory `ColimDiagram u M`
of diagrams `X : D₁ ⥤ M` whose relative colimit `colim^u X = Lan_u X` exists. Weak
equivalences are pointwise. A map `f` is a cofibration if it is a pointwise
cofibration and `colim^u f` is a pointwise cofibration.

This file proves CF1–CF3 for `ColimDiagram u M` (`precofibrationCategory_of_factorization`
takes CF4 as a hypothesis). The pushout axiom uses the universal property of the
left Kan extension: the pushout of `colim^u` of a cofibration is `colim^u` of the
pushout. No pointwise computation of `Lan_u` is needed. CF6 is not used.

This differs from the paper's Lemma 9.6.2, which assumes CF6. CF4 for the case
of interest is proved in `TelescopedColimitDiagrams.lean`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v w

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

section KanExtension

variable {C D H : Type*} [Category C] [Category D] [Category H] {L : C ⥤ D} {F : C ⥤ H}

/-- A left Kan extension from its universal property, stated with a descent map. -/
theorem isLeftKanExtension_of_desc (F' : D ⥤ H) (α : F ⟶ L ⋙ F')
    (desc : ∀ (G : D ⥤ H) (_ : F ⟶ L ⋙ G), F' ⟶ G)
    (fac : ∀ (G : D ⥤ H) (β : F ⟶ L ⋙ G), α ≫ Functor.whiskerLeft L (desc G β) = β)
    (uniq : ∀ (G : D ⥤ H) (γ₁ γ₂ : F' ⟶ G),
      α ≫ Functor.whiskerLeft L γ₁ = α ≫ Functor.whiskerLeft L γ₂ → γ₁ = γ₂) :
    F'.IsLeftKanExtension α :=
  ⟨⟨IsInitial.ofUniqueHom
    (fun G ↦ StructuredArrow.homMk (desc G.right G.hom) (fac G.right G.hom))
    (fun G m ↦ by
      apply StructuredArrow.ext
      apply uniq
      change _ = α ≫ Functor.whiskerLeft L (desc G.right G.hom)
      rw [fac]
      exact StructuredArrow.w m)⟩⟩

end KanExtension

namespace RelativeColimit

section Basic

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] (u : D₁ ⥤ D₂)
  (M : Type w) [Category.{v} M]

/-- Diagrams whose relative colimit along `u` exists. -/
def hasLanProperty : ObjectProperty (D₁ ⥤ M) := fun X ↦ u.HasLeftKanExtension X

/-- The paper's `M^{D₁}_{colim u}`. -/
abbrev ColimDiagram : Type _ := (hasLanProperty u M).FullSubcategory

variable {u M}

/-- The underlying diagram. -/
abbrev diag (X : ColimDiagram u M) : D₁ ⥤ M := X.obj

instance (X : ColimDiagram u M) : u.HasLeftKanExtension (diag X) := X.property

/-- The relative colimit `colim^u X`. -/
noncomputable abbrev lan (X : ColimDiagram u M) : D₂ ⥤ M := u.leftKanExtension (diag X)

/-- The unit `X ⟶ u* colim^u X`. -/
noncomputable abbrev unit (X : ColimDiagram u M) : diag X ⟶ u ⋙ lan X :=
  u.leftKanExtensionUnit (diag X)

/-- The relative colimit of a map. -/
noncomputable def lanMap {X Y : ColimDiagram u M} (f : X ⟶ Y) : lan X ⟶ lan Y :=
  (lan X).descOfIsLeftKanExtension (unit X) (lan Y) (f.hom ≫ unit Y)

@[reassoc]
theorem lanMap_unit {X Y : ColimDiagram u M} (f : X ⟶ Y) (d : D₁) :
    (unit X).app d ≫ (lanMap f).app (u.obj d) = f.hom.app d ≫ (unit Y).app d :=
  Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ _

theorem lanMap_id (X : ColimDiagram u M) : lanMap (𝟙 X) = 𝟙 _ := by
  apply (lan X).hom_ext_of_isLeftKanExtension (unit X)
  ext d
  simp [lanMap_unit]

theorem lanMap_comp {X Y Z : ColimDiagram u M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    lanMap (f ≫ g) = lanMap f ≫ lanMap g := by
  apply (lan X).hom_ext_of_isLeftKanExtension (unit X)
  ext d
  simp [lanMap_unit, lanMap_unit_assoc]

/-- A diagram all of whose values are initial is initial. -/
noncomputable def isInitialOfIsInitialObj {J : Type*} [Category J] (X : J ⥤ M)
    (hX : ∀ j, IsInitial (X.obj j)) : IsInitial X :=
  IsInitial.ofUniqueHom
    (fun G ↦ { app := fun j ↦ (hX j).to _, naturality := fun _ _ _ ↦ (hX _).hom_ext _ _ })
    (fun _ _ ↦ by ext j; exact (hX j).hom_ext _ _)

end Basic

section Structure

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] {u : D₁ ⥤ D₂}
  {M : Type w} [Category.{v} M] [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M]

instance : CategoryWithWeakEquivalences (ColimDiagram u M) where
  weakEquivalences := fun _ _ f ↦ ∀ d, WeakEquivalence (f.hom.app d)

instance : CategoryWithCofibrations (ColimDiagram u M) where
  cofibrations := fun _ _ f ↦
    (∀ d, Cofibration (f.hom.app d)) ∧ ∀ d, Cofibration ((lanMap f).app d)

omit [CategoryWithCofibrations M] in
theorem weakEquivalence_iff {X Y : ColimDiagram u M} (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ d, WeakEquivalence (f.hom.app d) :=
  ⟨fun h ↦ h.mem, fun h ↦ ⟨h⟩⟩

omit [CategoryWithWeakEquivalences M] in
theorem cofibration_iff {X Y : ColimDiagram u M} (f : X ⟶ Y) :
    Cofibration f ↔
      (∀ d, Cofibration (f.hom.app d)) ∧ ∀ d, Cofibration ((lanMap f).app d) :=
  ⟨fun h ↦ h.mem, fun h ↦ ⟨h⟩⟩

end Structure

section Initial

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] (u : D₁ ⥤ D₂)
  (M : Type w) [Category.{v} M] [HasInitial M]

/-- The initial diagram, with its relative colimit. -/
noncomputable def initialObj : ColimDiagram u M :=
  ⟨⊥_ (D₁ ⥤ M), by
    have hI : IsInitial (⊥_ (D₂ ⥤ M)) := initialIsInitial
    have hI' : IsInitial (⊥_ (D₁ ⥤ M)) := initialIsInitial
    have := isLeftKanExtension_of_desc (L := u) (⊥_ (D₂ ⥤ M)) (hI'.to _)
      (fun G _ ↦ hI.to G) (fun _ _ ↦ hI'.hom_ext _ _) (fun _ _ _ _ ↦ hI.hom_ext _ _)
    exact Functor.HasLeftKanExtension.mk (⊥_ (D₂ ⥤ M)) (hI'.to _)⟩

variable {u M}

/-- The initial diagram is initial in `ColimDiagram u M`. -/
noncomputable def initialObjIsInitial : IsInitial (initialObj u M) :=
  IsInitial.isInitialOfObj (hasLanProperty u M).ι _ initialIsInitial

noncomputable instance (X : ColimDiagram u M) : Unique (initialObj u M ⟶ X) :=
  ⟨⟨initialObjIsInitial.to X⟩, fun f ↦ initialObjIsInitial.hom_ext f _⟩

instance : HasInitial (ColimDiagram u M) := hasInitial_of_unique (initialObj u M)

/-- The values of an initial object of `ColimDiagram u M` are initial. -/
noncomputable def isInitialDiagObj {X : ColimDiagram u M} (hX : IsInitial X) (d : D₁) :
    IsInitial ((diag X).obj d) :=
  IsInitial.ofIso (initialIsInitial.isInitialObj ((evaluation D₁ M).obj d))
    (((evaluation D₁ M).obj d).mapIso
      ((hasLanProperty u M).ι.mapIso (initialObjIsInitial.uniqueUpToIso hX)))

/-- The underlying diagram of an initial object is initial. -/
noncomputable def isInitialDiag {X : ColimDiagram u M} (hX : IsInitial X) : IsInitial (diag X) :=
  isInitialOfIsInitialObj (diag X) (isInitialDiagObj hX)

/-- The relative colimit of an initial object is initial. -/
noncomputable def isInitialLan {X : ColimDiagram u M} (hX : IsInitial X) : IsInitial (lan X) :=
  IsInitial.ofUniqueHom
    (fun G ↦ (lan X).descOfIsLeftKanExtension (unit X) G ((isInitialDiag hX).to _))
    (fun _ _ ↦ (lan X).hom_ext_of_isLeftKanExtension (unit X) _ _
      ((isInitialDiag hX).hom_ext _ _))

end Initial

section Pushout

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] {u : D₁ ⥤ D₂}
  {M : Type w} [Category.{v} M]
  {A B C : ColimDiagram u M} {i : A ⟶ B} {f : A ⟶ C} {T : D₁ ⥤ M}
  {g : diag B ⟶ T} {j : diag C ⟶ T} (h : IsPushout i.hom f.hom g j)
  {P : D₂ ⥤ M} {l : lan B ⟶ P} {r : lan C ⟶ P} (hP : IsPushout (lanMap i) (lanMap f) l r)

include h hP

/-- The unit `T ⟶ u* P` of a pushout of diagrams, into the pushout of their
relative colimits. -/
noncomputable def pushoutUnit : T ⟶ u ⋙ P :=
  h.desc (unit B ≫ Functor.whiskerLeft u l) (unit C ≫ Functor.whiskerLeft u r) (by
    ext d
    have e₁ := lanMap_unit i d
    have e₂ := lanMap_unit f d
    have e₃ := congr_app hP.w (u.obj d)
    simp only [NatTrans.comp_app] at e₃
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
    rw [← reassoc_of% e₁, ← reassoc_of% e₂, e₃])

@[reassoc]
theorem inl_pushoutUnit : g ≫ pushoutUnit h hP = unit B ≫ Functor.whiskerLeft u l :=
  h.inl_desc _ _ _

@[reassoc]
theorem inr_pushoutUnit : j ≫ pushoutUnit h hP = unit C ≫ Functor.whiskerLeft u r :=
  h.inr_desc _ _ _

/-- **The relative colimit of a pushout.** The pushout of the relative colimits is
a left Kan extension of the pushout. -/
theorem isLeftKanExtension_pushout : P.IsLeftKanExtension (pushoutUnit h hP) := by
  refine isLeftKanExtension_of_desc P (pushoutUnit h hP)
    (fun G β ↦ hP.desc ((lan B).descOfIsLeftKanExtension (unit B) G (g ≫ β))
      ((lan C).descOfIsLeftKanExtension (unit C) G (j ≫ β)) ?_) ?_ ?_
  · apply (lan A).hom_ext_of_isLeftKanExtension (unit A)
    ext d
    have e₁ := lanMap_unit i d
    have e₂ := lanMap_unit f d
    have e₃ := congr_app h.w d
    simp only [NatTrans.comp_app] at e₃
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
    rw [reassoc_of% e₁, reassoc_of% e₂, Functor.descOfIsLeftKanExtension_fac_app,
      Functor.descOfIsLeftKanExtension_fac_app]
    simp only [NatTrans.comp_app]
    rw [reassoc_of% e₃]
  · intro G β
    apply h.hom_ext
    · rw [inl_pushoutUnit_assoc]
      ext d
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
      rw [← NatTrans.comp_app l, hP.inl_desc, Functor.descOfIsLeftKanExtension_fac_app]
      rfl
    · rw [inr_pushoutUnit_assoc]
      ext d
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
      rw [← NatTrans.comp_app r, hP.inr_desc, Functor.descOfIsLeftKanExtension_fac_app]
      rfl
  · intro G γ₁ γ₂ hγ
    apply hP.hom_ext
    · apply (lan B).hom_ext_of_isLeftKanExtension (unit B)
      have := g ≫= hγ
      rw [inl_pushoutUnit_assoc, inl_pushoutUnit_assoc] at this
      ext d
      have h' := congr_app this d
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h' ⊢
      exact h'
    · apply (lan C).hom_ext_of_isLeftKanExtension (unit C)
      have := j ≫= hγ
      rw [inr_pushoutUnit_assoc, inr_pushoutUnit_assoc] at this
      ext d
      have h' := congr_app this d
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h' ⊢
      exact h'

theorem hasLeftKanExtension_pushout : u.HasLeftKanExtension T :=
  have := isLeftKanExtension_pushout h hP
  Functor.HasLeftKanExtension.mk P (pushoutUnit h hP)

end Pushout

section Precofibration

variable {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] {u : D₁ ⥤ D₂}
  {M : Type w} [Category.{v} M] [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M]
  [HasInitial M] [ABCPrecofibrationCategory M]

/-- An initial object of `M` is cofibrant. -/
theorem isCofibrant_of_isInitial {I : M} (hI : IsInitial I) : IsCofibrant I := by
  let e : ⊥_ M ≅ I := initialIsInitial.uniqueUpToIso hI
  have := cofibration_of_isIso e.hom
  exact cofibrant_target e.hom

/-- Cofibrant objects of `ColimDiagram u M`: pointwise cofibrant diagrams with
pointwise cofibrant relative colimit. -/
theorem isCofibrant_iff (X : ColimDiagram u M) :
    IsCofibrant X ↔ (∀ d, IsCofibrant ((diag X).obj d)) ∧ ∀ d, IsCofibrant ((lan X).obj d) := by
  have hI : IsInitial (⊥_ (ColimDiagram u M)) := initialIsInitial
  have h₁ (d : D₁) : Cofibration ((initial.to X).hom.app d) ↔ IsCofibrant ((diag X).obj d) := by
    rw [isCofibrant_iff_of_isInitial (isInitialDiagObj hI d),
      (isInitialDiagObj hI d).hom_ext ((initial.to X).hom.app d) ((isInitialDiagObj hI d).to _)]
  have h₂ (d : D₂) : Cofibration ((lanMap (initial.to X)).app d) ↔ IsCofibrant ((lan X).obj d) := by
    let hL : IsInitial ((lan (⊥_ (ColimDiagram u M))).obj d) :=
      (isInitialLan hI).isInitialObj ((evaluation D₂ M).obj d)
    rw [isCofibrant_iff_of_isInitial hL, hL.hom_ext ((lanMap (initial.to X)).app d) (hL.to _)]
  change Cofibration (initial.to X) ↔ _
  rw [cofibration_iff]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨fun d ↦ (h₁ d).1 (a d), fun d ↦ (h₂ d).1 (b d)⟩,
    fun ⟨a, b⟩ ↦ ⟨fun d ↦ (h₁ d).2 (a d), fun d ↦ (h₂ d).2 (b d)⟩⟩

/-- Pushouts along cofibrations of cofibrant objects exist in `ColimDiagram u M`
and are computed in `D₁ ⥤ M`. -/
theorem exists_pushout {A B C : ColimDiagram u M} (i : A ⟶ B) (f : A ⟶ C) [hA : IsCofibrant A]
    [hC : IsCofibrant C] [hi : Cofibration i] :
    ∃ (E : ColimDiagram u M) (g : B ⟶ E) (j : C ⟶ E),
      IsPushout i f g j ∧ IsPushout i.hom f.hom g.hom j.hom := by
  obtain ⟨hA₁, hA₂⟩ := (isCofibrant_iff A).1 hA
  obtain ⟨hC₁, hC₂⟩ := (isCofibrant_iff C).1 hC
  obtain ⟨hi₁, hi₂⟩ := (cofibration_iff i).1 hi
  have hp (d : D₁) : HasPushout (i.hom.app d) (f.hom.app d) := by
    have := hA₁ d
    have := hC₁ d
    have := hi₁ d
    exact hasPushout _ _
  have hpL (d : D₂) : HasPushout ((lanMap i).app d) ((lanMap f).app d) := by
    have := hA₂ d
    have := hC₂ d
    have := hi₂ d
    exact hasPushout _ _
  have := hasPushout_of_pointwise i.hom f.hom hp
  have := hasPushout_of_pointwise (lanMap i) (lanMap f) hpL
  let sq := IsPushout.of_hasPushout i.hom f.hom
  let sqL := IsPushout.of_hasPushout (lanMap i) (lanMap f)
  let E : ColimDiagram u M := ⟨pushout i.hom f.hom, hasLeftKanExtension_pushout sq sqL⟩
  let g : B ⟶ E := ObjectProperty.homMk (pushout.inl i.hom f.hom)
  let j : C ⟶ E := ObjectProperty.homMk (pushout.inr i.hom f.hom)
  have sq' : IsPushout i.hom f.hom g.hom j.hom := sq
  exact ⟨E, g, j, IsPushout.of_map_of_faithful (hasLanProperty u M).ι sq', sq'⟩

/-- Pushouts along cofibrations of cofibrant objects are computed in `D₁ ⥤ M`. -/
theorem isPushout_hom {A B C E : ColimDiagram u M} {i : A ⟶ B} {f : A ⟶ C} {g : B ⟶ E}
    {j : C ⟶ E} (h : IsPushout i f g j) [IsCofibrant A] [IsCofibrant C] [Cofibration i] :
    IsPushout i.hom f.hom g.hom j.hom := by
  obtain ⟨E', g', j', h', h'a⟩ := exists_pushout i f
  have : PreservesColimit (span i f) (hasLanProperty u M).ι :=
    (h'.preservesColimit_span_iff (F := (hasLanProperty u M).ι)).2 h'a
  exact (hasLanProperty u M).ι.map_isPushout h

/-- CF3(1): cobase change of a cofibration is a cofibration. -/
theorem cofibration_of_isPushout' {A B C E : ColimDiagram u M} {i : A ⟶ B} {f : A ⟶ C}
    {g : B ⟶ E} {j : C ⟶ E} (h : IsPushout i f g j) [hA : IsCofibrant A] [hC : IsCofibrant C]
    [hi : Cofibration i] : Cofibration j := by
  obtain ⟨hA₁, hA₂⟩ := (isCofibrant_iff A).1 hA
  obtain ⟨hC₁, hC₂⟩ := (isCofibrant_iff C).1 hC
  obtain ⟨hi₁, hi₂⟩ := (cofibration_iff i).1 hi
  have ha := isPushout_hom h
  have hp (d : D₁) : HasPushout (i.hom.app d) (f.hom.app d) := by
    have := hA₁ d
    have := hC₁ d
    have := hi₁ d
    exact hasPushout _ _
  have hpL (d : D₂) : HasPushout ((lanMap i).app d) ((lanMap f).app d) := by
    have := hA₂ d
    have := hC₂ d
    have := hi₂ d
    exact hasPushout _ _
  have := hasPushout_of_pointwise (lanMap i) (lanMap f) hpL
  let sqL := IsPushout.of_hasPushout (lanMap i) (lanMap f)
  have := isLeftKanExtension_pushout ha sqL
  let φ := (lan E).descOfIsLeftKanExtension (unit E) _ (pushoutUnit ha sqL)
  have hφ : IsIso φ := (Functor.isLeftKanExtension_iff_isIso φ (unit E) (pushoutUnit ha sqL)
    (Functor.descOfIsLeftKanExtension_fac _ _ _ _)).1 inferInstance
  have hjφ : lanMap j ≫ φ = pushout.inr (lanMap i) (lanMap f) := by
    apply (lan C).hom_ext_of_isLeftKanExtension (unit C)
    have e₁ := inr_pushoutUnit ha sqL
    ext d
    have e₂ := congr_app e₁ d
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at e₂ ⊢
    rw [lanMap_unit_assoc, Functor.descOfIsLeftKanExtension_fac_app]
    simpa using e₂
  refine (cofibration_iff j).2 ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · have := hA₁ d
    have := hC₁ d
    have := hi₁ d
    exact cofibration_of_isPushout (isPushout_app ha hp d)
  · have := hA₂ d
    have := hC₂ d
    have := hi₂ d
    have hr : Cofibration ((pushout.inr (lanMap i) (lanMap f)).app d) :=
      cofibration_of_isPushout (isPushout_app sqL hpL d)
    have := cofibrant_target ((pushout.inr (lanMap i) (lanMap f)).app d)
    have := cofibration_of_isIso ((inv φ).app d)
    have e : (lanMap j).app d = (pushout.inr (lanMap i) (lanMap f)).app d ≫ (inv φ).app d := by
      rw [← hjφ, NatTrans.comp_app, Category.assoc, ← NatTrans.comp_app, IsIso.hom_inv_id,
        NatTrans.id_app, Category.comp_id]
    rw [e]
    infer_instance

/-- **Lemma 9.6.2′(1)(a), CF1–CF3.** Given CF4, `ColimDiagram u M` is a
precofibration category. CF6 is not used. -/
theorem precofibrationCategory_of_factorization
    (hfac : ∀ {A B : ColimDiagram u M} (f : A ⟶ B) [IsCofibrant A],
      ∃ (Z : ColimDiagram u M) (i : A ⟶ Z) (p : Z ⟶ B),
        Cofibration i ∧ WeakEquivalence p ∧ i ≫ p = f) :
    ABCPrecofibrationCategory (ColimDiagram u M) where
  initial_cofibrant := (isCofibrant_iff _).2
    ⟨fun d ↦ isCofibrant_of_isInitial (isInitialDiagObj initialIsInitial d),
      fun d ↦ isCofibrant_of_isInitial
        ((isInitialLan initialIsInitial).isInitialObj ((evaluation D₂ M).obj d))⟩
  cofibrations_comp := ⟨fun f g hf hg ↦ by
    obtain ⟨hf₁, hf₂⟩ := hf
    obtain ⟨hg₁, hg₂⟩ := hg
    refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
    · have := hf₁ d
      have := hg₁ d
      change Cofibration (f.hom.app d ≫ g.hom.app d)
      infer_instance
    · have := hf₂ d
      have := hg₂ d
      rw [lanMap_comp, NatTrans.comp_app]
      infer_instance⟩
  weakEquivalence_of_isIso f _ := (weakEquivalence_iff f).2 fun d ↦ by
    have : IsIso f.hom := (hasLanProperty u M).ι.map_isIso f
    exact weakEquivalence_of_isIso _
  cofibration_of_isIso {A B} f _ hA := by
    obtain ⟨hA₁, hA₂⟩ := (isCofibrant_iff A).1 hA
    have : IsIso f.hom := (hasLanProperty u M).ι.map_isIso f
    have : IsIso (lanMap f) := ⟨lanMap (inv f), by rw [← lanMap_comp, IsIso.hom_inv_id, lanMap_id],
      by rw [← lanMap_comp, IsIso.inv_hom_id, lanMap_id]⟩
    refine (cofibration_iff f).2 ⟨fun d ↦ ?_, fun d ↦ ?_⟩
    · have := hA₁ d
      exact cofibration_of_isIso _
    · have := hA₂ d
      exact cofibration_of_isIso _
  weakEquivalences_twoOutOfThree :=
    { comp_mem := fun f g hf hg d ↦ by
        have := hf d
        have := hg d
        change WeakEquivalence (f.hom.app d ≫ g.hom.app d)
        infer_instance
      of_postcomp := fun f g hg hfg d ↦ by
        have := hg d
        have : WeakEquivalence (f.hom.app d ≫ g.hom.app d) := hfg d
        exact weakEquivalence_of_postcomp _ (g.hom.app d)
      of_precomp := fun f g hf hfg d ↦ by
        have := hf d
        have : WeakEquivalence (f.hom.app d ≫ g.hom.app d) := hfg d
        exact weakEquivalence_of_precomp (f.hom.app d) _ }
  hasPushout i f _ _ _ := by
    obtain ⟨E, g, j, h, -⟩ := exists_pushout i f
    exact h.hasPushout
  cofibration_of_isPushout h _ _ _ := cofibration_of_isPushout' h
  weakEquivalence_of_isPushout {A B C E i f g j} h hA hC hi hw := by
    obtain ⟨hA₁, -⟩ := (isCofibrant_iff A).1 hA
    obtain ⟨hC₁, -⟩ := (isCofibrant_iff C).1 hC
    obtain ⟨hi₁, -⟩ := (cofibration_iff i).1 hi
    have ha := isPushout_hom h
    have hp (d : D₁) : HasPushout (i.hom.app d) (f.hom.app d) := by
      have := hA₁ d
      have := hC₁ d
      have := hi₁ d
      exact hasPushout _ _
    refine (weakEquivalence_iff j).2 fun d ↦ ?_
    have := hA₁ d
    have := hC₁ d
    have := hi₁ d
    have : WeakEquivalence (i.hom.app d) := (weakEquivalence_iff i).1 hw d
    exact weakEquivalence_of_isPushout (isPushout_app ha hp d)
  factorization f _ := hfac f

end Precofibration

end RelativeColimit

end ABCCofibrations
