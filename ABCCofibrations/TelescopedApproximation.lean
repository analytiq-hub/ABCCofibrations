/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedPointwiseStructure
public import ABCCofibrations.ReedyPrecofibrationCF5
public import ABCCofibrations.RestrictedDiagrams
public import ABCCofibrations.CofibrantSubcategory

/-! # Proposition 9.5.7′: `colim_q` is a cofibrant approximation

Let `Ẽ = T(Δ′D)` with `q : Ẽ ⥤ D`. Restricted Reedy `Ẽ`-diagrams (inverting the
arrows over isomorphisms of `D`) form a closed full subcategory of the Reedy
structure (`isPrecofibrationClosed_restricted`). On its cofibrant objects, the
left Kan extension along `q` is a functor `colimFunctor` to the pointwise
structure on `D ⥤ M`. Assuming T3c and two out of six, it is a cofibrant
approximation (`isCofibrantApproximation_colimFunctor`):

* CFA1: `colim_q` preserves the initial object and sends Reedy cofibrations to
  pointwise cofibrations (Thm. 9.4.2(1)(b) for `q`);
* CFA2: it detects weak equivalences, by Proposition 9.5.4′(b);
* CFA3: it preserves pushouts of cofibrations, since colimits commute with
  pointwise pushouts;
* CFA4: a map `colim_q A ⟶ B` factors as `colim_q` of a Reedy cofibration
  `A ⟶ Z` followed by a pointwise weak equivalence, by factoring the adjoint
  `A ⟶ q* B` and applying 9.5.4′(a).

CF6 is not used. The Reedy and pointwise structures, and the closedness of the
restricted diagrams, are theorems with the extra hypotheses
(`ReedyDiagram.precofibrationCategory_of_coproductCofibrationAxiom`,
`PointwiseDiagram.precofibrationCategory_telescoped`,
`isPrecofibrationClosed_restricted`); they enter here as instance arguments.

This differs from the paper's Proposition 9.5.7, which assumes CF6 and uses Δ′D.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

section Generic

variable {J K M : Type*} [Category J] [Category K] [Category M] (u : J ⥤ K)

theorem pointwiseLeftKanMap_id (X : J ⥤ M) [u.HasPointwiseLeftKanExtension X] :
    pointwiseLeftKanMap u (𝟙 X) = 𝟙 _ := by
  apply (u.leftKanExtension X).hom_ext_of_isLeftKanExtension (u.leftKanExtensionUnit X)
  ext j
  simp [pointwiseLeftKanMap_unit]

theorem pointwiseLeftKanMap_comp {X Y Z : J ⥤ M} [u.HasPointwiseLeftKanExtension X]
    [u.HasPointwiseLeftKanExtension Y] [u.HasPointwiseLeftKanExtension Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    pointwiseLeftKanMap u (f ≫ g) = pointwiseLeftKanMap u f ≫ pointwiseLeftKanMap u g := by
  apply (u.leftKanExtension X).hom_ext_of_isLeftKanExtension (u.leftKanExtensionUnit X)
  ext j
  simp [pointwiseLeftKanMap_unit, pointwiseLeftKanMap_unit_assoc]

/-- The left Kan extension of an initial diagram is initial. -/
noncomputable def isInitialLeftKanExtension {X : J ⥤ M} [u.HasPointwiseLeftKanExtension X]
    (hX : IsInitial X) : IsInitial (u.leftKanExtension X) :=
  IsInitial.ofUniqueHom
    (fun G ↦ (u.leftKanExtension X).descOfIsLeftKanExtension (u.leftKanExtensionUnit X) G
      (hX.to _))
    (fun _ _ ↦ (u.leftKanExtension X).hom_ext_of_isLeftKanExtension
      (u.leftKanExtensionUnit X) _ _ (hX.hom_ext _ _))

/-- A square of diagrams that is a pushout at every object is a pushout. -/
theorem isPushout_of_app {X Y Z T : J ⥤ M} {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ T}
    {k : Z ⟶ T} (w : f ≫ h = g ≫ k)
    (hp : ∀ j, IsPushout (f.app j) (g.app j) (h.app j) (k.app j)) : IsPushout f g h k :=
  IsPushout.of_isColimit (c := PushoutCocone.mk h k w)
    (evaluationJointlyReflectsColimits _ fun j ↦
      (PushoutCocone.isColimitMapCoconeEquiv _ ((evaluation J M).obj j)).symm (hp j).isColimit)

end Generic

section IsoConj

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

theorem weakEquivalence_conj_iff {A A' B B' : M} (e : A ≅ A') (g : A' ⟶ B') (e' : B ≅ B') :
    WeakEquivalence (e.hom ≫ g ≫ e'.inv) ↔ WeakEquivalence g := by
  have := weakEquivalence_of_isIso e.hom
  have := weakEquivalence_of_isIso e'.inv
  constructor
  · intro h
    have : WeakEquivalence (g ≫ e'.inv) := weakEquivalence_of_precomp e.hom _
    exact weakEquivalence_of_postcomp g e'.inv
  · intro _
    infer_instance

/-- A left Kan extension preserves a pointwise pushout at `k`, when the first map
of the extended square is a cofibration and the sources are cofibrant. -/
theorem isPushout_pointwiseLeftKanMap_app {J K : Type*} [Category J] [Category K] (u : J ⥤ K)
    {X Y Z T : J ⥤ M} [u.HasPointwiseLeftKanExtension X] [u.HasPointwiseLeftKanExtension Y]
    [u.HasPointwiseLeftKanExtension Z] [u.HasPointwiseLeftKanExtension T]
    {α : X ⟶ Y} {β : X ⟶ Z} {γ : Y ⟶ T} {δ : Z ⟶ T}
    (hT : ∀ j, IsPushout (α.app j) (β.app j) (γ.app j) (δ.app j)) (k : K)
    [IsCofibrant ((u.leftKanExtension X).obj k)] [IsCofibrant ((u.leftKanExtension Z).obj k)]
    [Cofibration ((pointwiseLeftKanMap u α).app k)] :
    IsPushout ((pointwiseLeftKanMap u α).app k) ((pointwiseLeftKanMap u β).app k)
      ((pointwiseLeftKanMap u γ).app k) ((pointwiseLeftKanMap u δ).app k) := by
  have e₁ : colimMap (Functor.whiskerLeft (CostructuredArrow.proj u k) α) =
      (u.leftKanExtensionObjIsoColimit X k).inv ≫ (pointwiseLeftKanMap u α).app k ≫
        (u.leftKanExtensionObjIsoColimit Y k).hom := by
    rw [pointwiseLeftKanMap_app]
    simp
  have : IsCofibrant ((u.leftKanExtension Y).obj k) :=
    cofibrant_target ((pointwiseLeftKanMap u α).app k)
  have := cofibration_of_isIso (u.leftKanExtensionObjIsoColimit X k).hom
  have : IsCofibrant (colimit (CostructuredArrow.proj u k ⋙ X)) :=
    cofibrant_target (u.leftKanExtensionObjIsoColimit X k).hom
  have := cofibration_of_isIso (u.leftKanExtensionObjIsoColimit Z k).hom
  have : IsCofibrant (colimit (CostructuredArrow.proj u k ⋙ Z)) :=
    cofibrant_target (u.leftKanExtensionObjIsoColimit Z k).hom
  have := cofibration_of_isIso (u.leftKanExtensionObjIsoColimit X k).inv
  have := cofibration_of_isIso (u.leftKanExtensionObjIsoColimit Y k).hom
  have : Cofibration (colimMap (Functor.whiskerLeft (CostructuredArrow.proj u k) α)) := by
    rw [e₁]
    infer_instance
  have := hasPushout (colimMap (Functor.whiskerLeft (CostructuredArrow.proj u k) α))
    (colimMap (Functor.whiskerLeft (CostructuredArrow.proj u k) β))
  obtain ⟨_, hsq⟩ := colimit_isPushout_of_pointwise
    (α := Functor.whiskerLeft (CostructuredArrow.proj u k) α)
    (β := Functor.whiskerLeft (CostructuredArrow.proj u k) β)
    (γ := Functor.whiskerLeft (CostructuredArrow.proj u k) γ)
    (δ := Functor.whiskerLeft (CostructuredArrow.proj u k) δ) (fun c ↦ hT c.left)
    (IsPushout.of_hasPushout _ _)
  rw [pointwiseLeftKanMap_app, pointwiseLeftKanMap_app, pointwiseLeftKanMap_app,
    pointwiseLeftKanMap_app]
  exact hsq.of_iso (u.leftKanExtensionObjIsoColimit X k).symm
    (u.leftKanExtensionObjIsoColimit Y k).symm (u.leftKanExtensionObjIsoColimit Z k).symm
    (u.leftKanExtensionObjIsoColimit T k).symm (by simp) (by simp) (by simp) (by simp)

end IsoConj

namespace TelescopedResolution

variable (D : Type) [SmallCategory D] (M : Type u) [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

/-- Restricted Reedy `Ẽ`-diagrams. -/
def restrictedProperty : ObjectProperty (ReedyDiagram (TelescopedResolution D) M) :=
  fun X ↦ IsTelescopedRestricted (X : TelescopedResolution D ⥤ M)

/-- The arrows of `Ẽ` over isomorphisms of `D`. -/
def isoArrows : MorphismProperty (TelescopedResolution D) :=
  fun _ _ f ↦ IsIso ((telescopedTerminal D).map f)

variable {D M}

omit [CategoryWithCofibrations M] [HasInitial M] [ABCPrecofibrationCategory M] in
theorem restrictedProperty_iff (X : ReedyDiagram (TelescopedResolution D) M) :
    restrictedProperty D M X ↔ IsRestrictedBy (isoArrows D) (X : TelescopedResolution D ⥤ M) :=
  ⟨fun h _ _ g hg ↦ h g hg, fun h _ _ g hg ↦ h g hg⟩

variable (h5 : CoproductCofibrationAxiom.{0} M)

include h5 in
/-- Restricted diagrams are closed in the Reedy structure on `Ẽ`-diagrams (the
CF1–CF4 part of Theorem 9.3.8(1)(a) for `Ẽ`), from CF5(1) alone. -/
theorem isPrecofibrationClosed_restricted
    [ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D) M)] :
    IsPrecofibrationClosed (restrictedProperty D M) := by
  have hcof : ReedyCofibrationsArePointwise (TelescopedResolution D) M :=
    ReedyDiagram.reedyCofibrationsArePointwise_of_isDirect h5
  exact
  { initial := (restrictedProperty_iff _).2
      (isRestrictedBy_initial _ _ (fun x ↦ ReedyDiagram.isInitialInitialObj x))
    of_isPushout := fun {A B E F i f g j} h hA hE hi hPA hPB hPE ↦ by
      obtain ⟨_, hAR⟩ := ReedyDiagram.isReedyCofibrant_of_isCofibrant hA
      obtain ⟨_, hER⟩ := ReedyDiagram.isReedyCofibrant_of_isCofibrant hE
      obtain ⟨_, _, hiR⟩ := (ReedyDiagram.cofibration_iff i).1 hi
      have hix (x : TelescopedResolution D) : Cofibration (NatTrans.app i x) := (hcof hiR x).2
      have hp (x : TelescopedResolution D) : HasPushout (NatTrans.app i x) (NatTrans.app f x) := by
        have := hAR.isCofibrant_obj x
        have := hER.isCofibrant_obj x
        have := hix x
        exact hasPushout _ _
      rw [restrictedProperty_iff]
      exact IsRestrictedBy.of_isPushout hAR.isCofibrant_obj
        hER.isCofibrant_obj hix (isPushout_app h hp) ((restrictedProperty_iff _).1 hPA)
        ((restrictedProperty_iff _).1 hPB) ((restrictedProperty_iff _).1 hPE)
    of_weakEquivalence := fun p hp hY ↦ by
      rw [restrictedProperty_iff]
      exact IsRestrictedBy.of_weakEquivalence p ((ReedyDiagram.weakEquivalence_iff p).1 hp)
        ((restrictedProperty_iff _).1 hY) }

variable [ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D) M)]
  [IsPrecofibrationClosed (restrictedProperty D M)]

variable (D M) in
/-- The source of `colim_q`: cofibrant restricted Reedy `Ẽ`-diagrams. -/
abbrev Source := CofibrantObject (ClosedSubcategory (restrictedProperty D M))

/-- The underlying `Ẽ`-diagram. -/
abbrev und (X : Source D M) : TelescopedResolution D ⥤ M := X.obj.obj

omit [ABCPrecofibrationCategory M] in
theorem isReedyCofibrant_und (X : Source D M) :
    ∃ _ : ∀ t, HasColimit (latchingDiagram (und X) t), IsReedyCofibrant (und X) := by
  have := (ClosedSubcategory.isCofibrant_iff _ X.obj).1 X.property
  exact ReedyDiagram.isReedyCofibrant_of_isCofibrant this

omit [ABCPrecofibrationCategory M]
  [ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D) M)] in
theorem isTelescopedRestricted_und (X : Source D M) : IsTelescopedRestricted (und X) :=
  X.obj.property

include h5 in
theorem hasLan (X : Source D M) : (telescopedTerminal D).HasPointwiseLeftKanExtension (und X) := by
  obtain ⟨_, hX⟩ := isReedyCofibrant_und X
  exact (reedyCofibrant_leftKanExtension h5 (und X) hX).1

omit [ABCPrecofibrationCategory M]
  [ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D) M)] in
/-- The underlying map of a cofibration of `Source` is a Reedy cofibration. -/
theorem isReedyCofibration_of_cofibration {X Y : Source D M} (f : X ⟶ Y) [Cofibration f] :
    ∃ (_ : ∀ t, HasColimit (latchingDiagram (und X) t))
      (_ : ∀ t, HasColimit (latchingDiagram (und Y) t)), IsReedyCofibration f.hom.hom := by
  have h : Cofibration f.hom := cofibrantObject_hom_cofibration f
  have := (ClosedSubcategory.cofibration_iff _ f.hom).1 h
  exact (ReedyDiagram.cofibration_iff _).1 this

omit [ABCPrecofibrationCategory M]
  [ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D) M)] in
theorem weakEquivalence_source_iff {X Y : Source D M} (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ t, WeakEquivalence (f.hom.hom.app t) := by
  have h₁ : WeakEquivalence f ↔ WeakEquivalence f.hom := by
    simp only [weakEquivalence_iff]
    rfl
  rw [h₁, ClosedSubcategory.weakEquivalence_iff]
  exact ReedyDiagram.weakEquivalence_iff _

/-- **The functor `colim_q`** on cofibrant restricted Reedy `Ẽ`-diagrams. -/
noncomputable def colimFunctor : Source D M ⥤ PointwiseDiagram D M where
  obj X :=
    haveI := hasLan h5 X
    ((telescopedTerminal D).leftKanExtension (und X) : D ⥤ M)
  map {X Y} f :=
    haveI := hasLan h5 X
    haveI := hasLan h5 Y
    pointwiseLeftKanMap (telescopedTerminal D) f.hom.hom
  map_id X := by
    have := hasLan h5 X
    exact pointwiseLeftKanMap_id _ _
  map_comp {X Y Z} f g := by
    have := hasLan h5 X
    have := hasLan h5 Y
    have := hasLan h5 Z
    exact pointwiseLeftKanMap_comp _ f.hom.hom g.hom.hom

theorem colimFunctor_map_app {X Y : Source D M} (f : X ⟶ Y) (d : D) :
    letI := hasLan h5 X
    letI := hasLan h5 Y
    ((colimFunctor h5).map f).app d =
      (pointwiseLeftKanMap (telescopedTerminal D) f.hom.hom).app d :=
  rfl

/-- The underlying diagram of the initial object is initial. -/
noncomputable def isInitial_und_initial : IsInitial (und (⊥_ (Source D M))) := by
  let h₁ : IsInitial (CofibrantObject.ι.obj (⊥_ (Source D M))) :=
    IsInitial.isInitialObj CofibrantObject.ι _ initialIsInitial
  let P := restrictedProperty D M
  exact IsInitial.ofIso initialIsInitial
    ((ClosedSubcategory.ι P).mapIso ((ClosedSubcategory.initialObjIsInitial P).uniqueUpToIso h₁))

/-- **CFA1**, initial object. -/
theorem preservesInitial_colimFunctor :
    PreservesColimit (Functor.empty.{0} (Source D M)) (colimFunctor h5) := by
  have := hasLan h5 (⊥_ (Source D M))
  apply preservesColimit_of_preserves_colimit_cocone (initialIsInitial (C := Source D M))
  exact (isColimitMapCoconeEmptyCoconeEquiv (colimFunctor h5) _).symm
    (isInitialLeftKanExtension (telescopedTerminal D) isInitial_und_initial)

/-- **CFA1**, cofibrations. -/
theorem cofibration_colimFunctor_map {X Y : Source D M} (f : X ⟶ Y) [Cofibration f] :
    Cofibration ((colimFunctor h5).map f) := by
  obtain ⟨_, _, hf⟩ := isReedyCofibration_of_cofibration f
  obtain ⟨_, _, h⟩ := cofibration_pointwiseLeftKanMap h5 hf
  exact ⟨fun d ↦ h d⟩

variable (h5t : TrivialCoproductAxiom.{0} M)
  (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
    WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
  (hT : Zigzag.ConstantTelescopeAxiom M)

include h5t h26 hT in
/-- **CFA2.** `colim_q` detects weak equivalences (Proposition 9.5.4′(b)). -/
theorem weakEquivalence_colimFunctor_map_iff {X Y : Source D M} (f : X ⟶ Y) :
    WeakEquivalence ((colimFunctor h5).map f) ↔ WeakEquivalence f := by
  have := hasLan h5 X
  have := hasLan h5 Y
  obtain ⟨_, hXR⟩ := isReedyCofibrant_und X
  obtain ⟨_, hYR⟩ := isReedyCofibrant_und Y
  obtain ⟨_, _, hiff⟩ := telescoped_colimMap_weakEquivalence_iff h5 h5t h26 hT (und X) (und Y)
    hXR hYR (isTelescopedRestricted_und X) (isTelescopedRestricted_und Y) f.hom.hom
  rw [weakEquivalence_source_iff, hiff]
  have hpt : WeakEquivalence ((colimFunctor h5).map f) ↔
      ∀ d, WeakEquivalence (((colimFunctor h5).map f).app d) :=
    ⟨fun h ↦ h.mem, fun h ↦ ⟨h⟩⟩
  rw [hpt]
  refine forall_congr' fun d ↦ ?_
  rw [colimFunctor_map_app, pointwiseLeftKanMap_app]
  exact weakEquivalence_conj_iff _ _ _

/-- **CFA3.** `colim_q` preserves pushouts of cofibrations: colimits commute with
pointwise pushouts. -/
theorem isPushout_colimFunctor_map {A B E P : Source D M} {i : A ⟶ B} {j : A ⟶ E}
    {k : B ⟶ P} {l : E ⟶ P} [Cofibration i] [Cofibration j] (h : IsPushout i j k l) :
    IsPushout ((colimFunctor h5).map i) ((colimFunctor h5).map j) ((colimFunctor h5).map k)
      ((colimFunctor h5).map l) := by
  have hcof : ReedyCofibrationsArePointwise (TelescopedResolution D) M :=
    ReedyDiagram.reedyCofibrationsArePointwise_of_isDirect h5
  let P' := restrictedProperty D M
  have h₁ : IsPushout i.hom j.hom k.hom l.hom := CofibrantObject.ι.map_isPushout h
  have h₂ : IsPushout i.hom.hom j.hom.hom k.hom.hom l.hom.hom :=
    (ClosedSubcategory.ι P').map_isPushout h₁
  obtain ⟨_, _, hi⟩ := isReedyCofibration_of_cofibration i
  obtain ⟨_, hER⟩ := isReedyCofibrant_und E
  have hpt := isPushout_app h₂ (hasPushout_app_of hcof j.hom.hom hi hER)
  have := hasLan h5 A
  have := hasLan h5 B
  have := hasLan h5 E
  have := hasLan h5 P
  let q := telescopedTerminal D
  have hw : (colimFunctor h5).map i ≫ (colimFunctor h5).map k =
      (colimFunctor h5).map j ≫ (colimFunctor h5).map l := by
    rw [← (colimFunctor h5).map_comp, h.w, (colimFunctor h5).map_comp]
  refine isPushout_of_app (J := D) hw fun d ↦ ?_
  obtain ⟨_, hLA⟩ := reedyCofibrant_leftKanExtension h5 (und A) (isReedyCofibrant_und A).2
  obtain ⟨_, hLE⟩ := reedyCofibrant_leftKanExtension h5 (und E) (isReedyCofibrant_und E).2
  have := hLA d
  have := hLE d
  have : Cofibration ((pointwiseLeftKanMap q i.hom.hom).app d) :=
    (cofibration_colimFunctor_map h5 i).mem d
  exact isPushout_pointwiseLeftKanMap_app q (α := i.hom.hom) (β := j.hom.hom)
    (γ := k.hom.hom) (δ := l.hom.hom) hpt d

include h5t h26 hT in
/-- **CFA4.** A map `colim_q A ⟶ B` factors as `colim_q` of a cofibration followed
by a pointwise weak equivalence. -/
theorem factorization_colimFunctor {A : Source D M} {B : PointwiseDiagram D M}
    (f : (colimFunctor h5).obj A ⟶ B) :
    ∃ (Z : Source D M) (i : A ⟶ Z) (p : (colimFunctor h5).obj Z ⟶ B),
      Cofibration i ∧ WeakEquivalence p ∧ (colimFunctor h5).map i ≫ p = f := by
  have := hasLan h5 A
  obtain ⟨hLA, hAR⟩ := isReedyCofibrant_und A
  let q := telescopedTerminal D
  let B₀ : D ⥤ M := B
  let f₀ : q.leftKanExtension (und A) ⟶ B₀ := f
  let fb : und A ⟶ q ⋙ B₀ := q.leftKanExtensionUnit (und A) ≫ Functor.whiskerLeft q f₀
  obtain ⟨Z₀, hLZ, i₀, r, hi₀, hr, hfac⟩ := reedy_factorization_small h5 hAR fb
  have hZR : IsReedyCofibrant Z₀ := hi₀.2.1
  have hZres : IsTelescopedRestricted Z₀ :=
    isTelescopedRestricted_of_weakEquivalence r hr (isTelescopedRestricted_comp B₀)
  let Z₁ : ClosedSubcategory (restrictedProperty D M) :=
    ClosedSubcategory.mk _ (Z₀ : ReedyDiagram (TelescopedResolution D) M) hZres
  have : IsCofibrant Z₁ := (ClosedSubcategory.isCofibrant_iff _ _).2
    (ReedyDiagram.isCofibrant_of_isReedyCofibrant (X := (Z₀ : ReedyDiagram _ M)) hZR)
  let Z : Source D M := CofibrantObject.mk Z₁
  let i : A ⟶ Z := ObjectProperty.homMk (ClosedSubcategory.homMk _ (X := A.obj) (Y := Z₁) i₀)
  have hi : Cofibration i := by
    have : Cofibration ((ClosedSubcategory.ι (restrictedProperty D M)).map i.hom) :=
      (ReedyDiagram.cofibration_iff _).2 ⟨hLA, hLZ, hi₀⟩
    exact ⟨((ClosedSubcategory.cofibration_iff _ i.hom).2 this).mem⟩
  have : q.HasPointwiseLeftKanExtension Z₀ := hasLan h5 Z
  let p : (colimFunctor h5).obj Z ⟶ B := lanDesc (X := Z₀) (Y := B₀) r
  refine ⟨Z, i, p, hi, ⟨fun d ↦ weakEquivalence_lanDesc h5 h5t h26 hT Z₀ hZR hZres r hr d⟩, ?_⟩
  apply (q.leftKanExtension (und A)).hom_ext_of_isLeftKanExtension (q.leftKanExtensionUnit (und A))
  ext t
  change (q.leftKanExtensionUnit (und A)).app t ≫
      (pointwiseLeftKanMap q i₀).app (q.obj t) ≫ (lanDesc (Y := B₀) r).app (q.obj t) =
    (q.leftKanExtensionUnit (und A)).app t ≫ f₀.app (q.obj t)
  rw [pointwiseLeftKanMap_unit_assoc, lanDesc_unit]
  exact congrArg (fun φ ↦ NatTrans.app φ t) hfac

include h5t h26 hT in
/-- **Proposition 9.5.7′.** Assume CF5, T3c and two out of six. On cofibrant
restricted Reedy `Ẽ`-diagrams, `colim_q` is a cofibrant approximation of the
pointwise structure on `D ⥤ M`. CF6 is not used. -/
theorem isCofibrantApproximation_colimFunctor
    [ABCPrecofibrationCategory (PointwiseDiagram D M)] :
    IsCofibrantApproximation (colimFunctor (D := D) h5) where
  source_cofibrant _ := inferInstance
  preservesInitial := preservesInitial_colimFunctor h5
  map_cofibration i _ := cofibration_colimFunctor_map h5 i
  weakEquivalence_map_iff f := weakEquivalence_colimFunctor_map_iff h5 h5t h26 hT f
  map_isPushout h := isPushout_colimFunctor_map h5 h
  factorization f := factorization_colimFunctor h5 h5t h26 hT f

end TelescopedResolution

namespace TelescopedResolution

variable {D : Type} [SmallCategory D] {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

/-- **Proposition 9.5.7′**, with every structure supplied from the hypotheses.
Assume CF5, T3c and two out of six. Then the Reedy structure on `Ẽ`-diagrams,
the closedness of restricted diagrams and the pointwise structure on `D ⥤ M` all
hold, and `colim_q` is a cofibrant approximation. CF6 is not used. -/
theorem exists_isCofibrantApproximation_colimFunctor (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M) :
    ∃ (_ : ABCPrecofibrationCategory (ReedyDiagram (TelescopedResolution D) M))
      (_ : IsPrecofibrationClosed (restrictedProperty D M))
      (_ : ABCPrecofibrationCategory (PointwiseDiagram D M)),
      IsCofibrantApproximation (colimFunctor (D := D) h5) := by
  have := ReedyDiagram.precofibrationCategory_of_coproductCofibrationAxiom
    (D := TelescopedResolution D) h5
  have := isPrecofibrationClosed_restricted (D := D) h5
  have := PointwiseDiagram.precofibrationCategory_telescoped (D := D) h5 h5t h26 hT
  exact ⟨_, _, _, isCofibrantApproximation_colimFunctor h5 h5t h26 hT⟩

end TelescopedResolution

end ABCCofibrations
