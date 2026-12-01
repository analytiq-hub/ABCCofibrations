/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ReedySmallFactorization
public import ABCCofibrations.ReedyStructure
public import ABCCofibrations.ReedyPointwise
public import ABCCofibrations.ReedyBoundedMaps
public import ABCCofibrations.HomotopyIsomorphisms
public import ABCCofibrations.SaturatedStructure
public import ABCCofibrations.Extension

/-! # Conservation for direct diagrams (Theorem 9.7.1, direct case)

Let `M` satisfy CF1–CF5 and let `D` be a small direct category. A map `f : A ⟶ B`
of `D`-diagrams whose components are isomorphisms in `ho M` is an isomorphism in
the homotopy category of `D`-diagrams with the pointwise weak equivalences
(`isIso_map_of_isIso_app_of_isDirect`). Neither two out of six nor saturation of `W`
is assumed, and CF6 is not used.

The proof is the degree induction of the paper. The key step is a Reedy version of
Lemma 7.2.1 (`reedy_conservation_small`): if `f : X ⟶ Y` is a map of Reedy cofibrant
diagrams whose components are inverted in `ho M`, there is a Reedy cofibration
`a : Y ⟶ Z` with `f ≫ a` a pointwise weak equivalence. At a new object `d`:

* the latching map of `f ≫ a` is a weak equivalence (bounded Reedy colimits), and the
  latching map of `f` is inverted in `ho M` (the same theorem in `Saturated M`), so the
  map `φ : L_d Y ⟶ L_d Z` is inverted in `ho M`;
* hence so is the pushout `Y_d ⟶ Y_d ⊔_{L_d Y} L_d Z` (left properness for cofibrant
  objects in `Saturated M`), and so is `f_d` followed by it;
* Lemma 7.2.1 supplies a cofibration `k` out of the pushout with
  `f_d ≫ inl ≫ k` a weak equivalence, which defines `Z_d` and `a_d`.

The layers are glued as in the Reedy factorization (`reedy_factorization_small`).
Conservation follows: replace `f` by a Reedy cofibration `a` between Reedy cofibrant
diagrams, apply the step to `a` and then to the resulting `b`, and conclude from
`a ≫ b` and `b ≫ c` being weak equivalences.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
universe w v u
open CategoryTheory Limits HomotopicalAlgebra
namespace ABCCofibrations
open ABCPrecofibrationCategory

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

/-- Bounded colimits of Reedy cofibrant diagrams preserve maps inverted in `ho M`:
Theorem 9.3.5(1)(c) applied in the saturated structure. -/
theorem isIso_Q_colimMap_bounded (h5 : CoproductCofibrationAxiom.{w} M)
    (h5t : TrivialCoproductAxiom.{w} M) (N : ℕ) (J : Type w) [SmallCategory J]
    (deg : J → ℕ) (hdeg : ∀ {a b : J} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)
    (hb : ∀ j, deg j < N) (X Y : J ⥤ M)
    [∀ j, HasColimit (latchingDiagram X j)] [∀ j, HasColimit (latchingDiagram Y j)]
    (f : X ⟶ Y) (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y)
    (hw : ∀ j, IsIso ((weakEquivalences M).Q.map (f.app j))) :
    ∃ (_ : HasColimit X) (_ : HasColimit Y),
      IsIso ((weakEquivalences M).Q.map (colimMap f)) := by
  let := saturated_precofibrationCategory (C := M)
  let X' : J ⥤ Saturated M := X
  let Y' : J ⥤ Saturated M := Y
  have : ∀ j, HasColimit (latchingDiagram X' j) := fun j ↦
    (inferInstance : HasColimit (latchingDiagram X j))
  have : ∀ j, HasColimit (latchingDiagram Y' j) := fun j ↦
    (inferInstance : HasColimit (latchingDiagram Y j))
  obtain ⟨hX', hY', hW⟩ := reedyCofibrant_colimMap_weakEquivalence_bounded
    (M := Saturated M) (saturated_coproductCofibrationAxiom h5)
    (saturated_trivialCoproductAxiom h5 h5t) N J deg hdeg hb X' Y' (f : X' ⟶ Y') hX hY
    (fun j ↦ ⟨hw j⟩)
  exact ⟨hX', hY', hW.mem⟩

/-- The cobase change of a map inverted in `ho M` between cofibrant objects, along a
cofibration, is inverted in `ho M`. -/
theorem isIso_Q_map_of_isPushout {A B D E : M} {i : A ⟶ B} {g : A ⟶ D} {j : B ⟶ E}
    {k : D ⟶ E} (sq : IsPushout i g j k) (hA : IsCofibrant A) (hD : IsCofibrant D)
    (hi : Cofibration i) (hg : IsIso ((weakEquivalences M).Q.map g)) :
    IsIso ((weakEquivalences M).Q.map j) := by
  let := saturated_precofibrationCategory (C := M)
  have : IsCofibrant (C := Saturated M) A := hA
  have : IsCofibrant (C := Saturated M) D := hD
  have : Cofibration (C := Saturated M) i := hi
  have : WeakEquivalence (C := Saturated M) g := ⟨hg⟩
  exact (weakEquivalence_of_isPushout_of_cofibration (C := Saturated M) sq).mem

namespace ReedyLayer

variable {D : Type w} [SmallCategory D] (P : ObjectProperty D)
  (hmax : ∀ d, ¬ P d → ∀ e (f : d ⟶ e), ∃ h : d = e, f = eqToHom h)
  (d : Objects P) (deg : D → ℕ)
  (hdeg : ∀ {a b : D} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)

include hdeg in
/-- The conservation step at one new object of a layer. -/
theorem exists_conservation_at_new_object
    (h5 : CoproductCofibrationAxiom.{w} M) (h5t : TrivialCoproductAxiom.{w} M)
    {X Y : D ⥤ M} [∀ e, HasColimit (latchingDiagram X e)]
    [∀ e, HasColimit (latchingDiagram Y e)] (hX : IsReedyCofibrant X)
    (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hf : ∀ e, IsIso ((weakEquivalences M).Q.map (f.app e)))
    (Z : P.FullSubcategory ⥤ M) [∀ e, HasColimit (latchingDiagram Z e)]
    (hZ : IsReedyCofibrant Z) (a : P.ι ⋙ Y ⟶ Z)
    (hw : ∀ e, WeakEquivalence (f.app e.obj ≫ a.app e)) :
    ∃ (_ : HasColimit (latchingToOld P hmax d ⋙ Z))
      (c : Cocone (latchingToOld P hmax d ⋙ Z)) (i : Y.obj d.val ⟶ c.pt),
      (∀ j : LatchingCategory d.val,
        Y.map j.obj.hom ≫ i = a.app ((latchingToOld P hmax d).obj j) ≫ c.ι.app j) ∧
      WeakEquivalence (f.app d.val ≫ i) ∧
      ∃ (Q : M) (l : Y.obj d.val ⟶ Q)
        (t : colimit (latchingToOld P hmax d ⋙ Z) ⟶ Q) (k : Q ⟶ c.pt),
        IsPushout (latchingMap Y d.val)
          (colimMap (Functor.whiskerLeft (latchingToOld P hmax d) a)) l t ∧
        l ≫ k = i ∧ t ≫ k = colimit.desc _ c ∧ Cofibration k := by
  let L := (weakEquivalences M).Q
  obtain ⟨hLZ, hLC⟩ := colimit_latchingToOld P hmax d deg hdeg h5 Z hZ
  let K := latchingToOld P hmax d ⋙ Z
  have : HasColimit (latchingToOld P hmax d ⋙ P.ι ⋙ Y) := inferInstanceAs
    (HasColimit (latchingDiagram Y d.val))
  let φ := colimMap (Functor.whiskerLeft (latchingToOld P hmax d) a)
  let ψ := colimMap (latchingNat f d.val)
  let η : latchingDiagram X d.val ⟶ K :=
    Functor.whiskerLeft (latchingToOld P hmax d) (Functor.whiskerLeft P.ι f ≫ a)
  obtain ⟨_, hRX⟩ := isReedyCofibrant_latching deg hdeg X (d := d.val) hX
  obtain ⟨_, hRY⟩ := isReedyCofibrant_latching deg hdeg Y (d := d.val) hY
  obtain ⟨_, hRZ⟩ := isReedyCofibrant_latchingToOld P hmax d deg hdeg Z hZ
  obtain ⟨_, _, hη⟩ := reedyCofibrant_colimMap_weakEquivalence_bounded h5 h5t (deg d.val)
    (LatchingCategory d.val) (fun j ↦ deg j.obj.left) (hdeg_latching deg hdeg d.val)
    (deg_latching_lt deg hdeg d.val) (latchingDiagram X d.val) K η hRX hRZ
    (fun j ↦ hw ((latchingToOld P hmax d).obj j))
  obtain ⟨_, _, hψ⟩ := isIso_Q_colimMap_bounded h5 h5t (deg d.val)
    (LatchingCategory d.val) (fun j ↦ deg j.obj.left) (hdeg_latching deg hdeg d.val)
    (deg_latching_lt deg hdeg d.val) (latchingDiagram X d.val) (latchingDiagram Y d.val)
    (latchingNat f d.val) hRX hRY (fun j ↦ hf j.obj.left)
  have hηψ : colimMap η = ψ ≫ φ := by
    apply colimit.hom_ext
    intro j
    simp only [ψ, φ, η, ι_colimMap, ι_colimMap_assoc]
    erw [NatTrans.comp_app, Category.assoc, latchingNat_app]
    rfl
  have hφ : IsIso (L.map φ) := by
    have : IsIso (L.map (colimMap η)) := Localization.inverts L _ _ hη.mem
    rw [hηψ, L.map_comp] at this
    exact IsIso.of_isIso_comp_left (L.map ψ) (L.map φ)
  obtain ⟨hLY, hiY⟩ := hY d.val
  obtain ⟨hLX, hiX⟩ := hX d.val
  have : IsCofibrant (X.obj d.val) := cofibrant_target (latchingMap X d.val)
  have : HasPushout (latchingMap Y d.val) φ := hasPushout _ _
  let sq := IsPushout.of_hasPushout (latchingMap Y d.val) φ
  have := cofibration_of_isPushout sq
  have := cofibrant_target (pushout.inr (latchingMap Y d.val) φ)
  have hinl : IsIso (L.map (pushout.inl (latchingMap Y d.val) φ)) :=
    isIso_Q_map_of_isPushout sq hLY hLC hiY hφ
  have : IsIso (L.map (f.app d.val ≫ pushout.inl (latchingMap Y d.val) φ)) := by
    rw [L.map_comp]
    have := hf d.val
    infer_instance
  obtain ⟨T, -, k, -, hk, -, hwk, -⟩ :=
    (isIso_map_iff L (f.app d.val ≫ pushout.inl (latchingMap Y d.val) φ)).1 this
  let c : Cocone K :=
    { pt := T
      ι :=
        { app := fun j ↦ colimit.ι K j ≫ pushout.inr (latchingMap Y d.val) φ ≫ k
          naturality := fun j j' g ↦ by simp [← Category.assoc] } }
  refine ⟨hLZ, c, pushout.inl _ _ ≫ k, ?_, ?_, _, _, _, k, sq, rfl, ?_, hk⟩
  · intro j
    have h := congrArg (fun t ↦ colimit.ι (latchingDiagram Y d.val) j ≫ t ≫ k) sq.w
    change colimit.ι (latchingDiagram Y d.val) j ≫ (latchingMap Y d.val ≫
      pushout.inl _ _) ≫ k = _ at h
    erw [Category.assoc, ι_latchingMap_assoc] at h
    simp only [Category.assoc] at h
    change Y.map j.obj.hom ≫ pushout.inl _ _ ≫ k =
      colimit.ι (latchingToOld P hmax d ⋙ P.ι ⋙ Y) j ≫ φ ≫ pushout.inr _ _ ≫ k at h
    erw [ι_colimMap_assoc] at h
    exact h
  · rw [← Category.assoc]
    exact hwk
  · apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc]

include hmax hdeg in
/-- Extend a conservation step over a whole maximal layer, compatibly with the
given one on the old subcategory. -/
theorem conservation_layer
    (h5 : CoproductCofibrationAxiom.{w} M) (h5t : TrivialCoproductAxiom.{w} M)
    {X Y : D ⥤ M} [∀ e, HasColimit (latchingDiagram X e)]
    [∀ e, HasColimit (latchingDiagram Y e)] (hX : IsReedyCofibrant X)
    (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hf : ∀ e, IsIso ((weakEquivalences M).Q.map (f.app e)))
    (Z : P.FullSubcategory ⥤ M) [∀ e, HasColimit (latchingDiagram Z e)]
    [∀ e, HasColimit (latchingDiagram (P.ι ⋙ Y) e)]
    (a : P.ι ⋙ Y ⟶ Z) (ha : IsReedyCofibration a)
    (hw : ∀ e, WeakEquivalence (f.app e.obj ≫ a.app e)) :
    ∃ (Z' : D ⥤ M) (_ : ∀ e, HasColimit (latchingDiagram Z' e)) (a' : Y ⟶ Z')
      (e : P.ι ⋙ Z' ≅ Z),
      IsReedyCofibration a' ∧ (∀ d, WeakEquivalence (f.app d ≫ a'.app d)) ∧
      Functor.whiskerLeft P.ι a' ≫ e.hom = a := by
  classical
  have : IsDirect D := ⟨⟨deg, hdeg⟩⟩
  choose hLZ c i hi hwi hrel using
    (fun d : Objects P ↦ exists_conservation_at_new_object P hmax d deg hdeg h5 h5t hX hY f
      hf Z ha.2.1 a hw)
  have hL (d : Objects P) : IsCofibrant (colimit (latchingToOld P hmax d ⋙ Z)) :=
    (colimit_latchingToOld P hmax d deg hdeg h5 Z ha.2.1).choose_spec
  have : ∀ d : Objects P, HasColimit (latchingToOld P hmax d ⋙ P.ι ⋙ Y) :=
    fun d ↦ inferInstanceAs (HasColimit (latchingDiagram Y d.val))
  obtain ⟨hCol, hA⟩ := isReedyCofibration_extensionLift P hmax Z c Y hY a ha i hi hL hrel
  let a' := extensionLift P hmax Y a i hi
  refine ⟨extension P hmax Z c, hCol, a', extensionRestrictIso P hmax Z c, hA, ?_, ?_⟩
  · intro d
    by_cases hd : P d
    · change WeakEquivalence (f.app d ≫ (extensionLift P hmax Y a i hi).app d)
      rw [extensionLift_app_old P hmax Y a i hi hd, ← Category.assoc]
      have := weakEquivalence_of_isIso (extensionObjIsoOld P hmax Z c hd).inv
      have : WeakEquivalence (f.app d ≫ a.app ⟨d, hd⟩) := hw ⟨d, hd⟩
      infer_instance
    · change WeakEquivalence (f.app d ≫ (extensionLift P hmax Y a i hi).app d)
      rw [show d = (⟨d, hd⟩ : Objects P).val from rfl,
        extensionLift_app_new P hmax Y a i hi ⟨d, hd⟩, ← Category.assoc]
      have := weakEquivalence_of_isIso (extensionObjIsoNew P hmax Z c ⟨d, hd⟩).inv
      have := hwi ⟨d, hd⟩
      infer_instance
  · ext e
    change a'.app e.obj ≫ (extensionObjIsoOld P hmax Z c e.property).hom = a.app e
    rw [extensionLift_app_old P hmax Y a i hi e.property]
    simp

end ReedyLayer

variable {D : Type w} [SmallCategory D] (deg : D → ℕ)
  (hdeg : ∀ {a b : D} (g : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, g = eqToHom h)

include hdeg in
/-- Extend a conservation step to the next degree truncation, compatibly with the
given one on the preceding truncation. -/
theorem reedy_conservation_next_truncation (h5 : CoproductCofibrationAxiom.{w} M)
    (h5t : TrivialCoproductAxiom.{w} M) {X Y : D ⥤ M}
    [∀ d, HasColimit (latchingDiagram X d)] [∀ d, HasColimit (latchingDiagram Y d)]
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hf : ∀ e, IsIso ((weakEquivalences M).Q.map (f.app e)))
    (n : ℕ) (Z : (degreeBelow deg n).FullSubcategory ⥤ M)
    [∀ e, HasColimit (latchingDiagram Z e)]
    [∀ e, HasColimit (latchingDiagram ((degreeBelow deg n).ι ⋙ Y) e)]
    [∀ e, HasColimit (latchingDiagram ((degreeBelow deg (n + 1)).ι ⋙ Y) e)]
    (a : (degreeBelow deg n).ι ⋙ Y ⟶ Z) (ha : IsReedyCofibration a)
    (hw : ∀ e, WeakEquivalence (f.app e.obj ≫ a.app e)) :
    ∃ (Z' : (degreeBelow deg (n + 1)).FullSubcategory ⥤ M)
      (_ : ∀ e, HasColimit (latchingDiagram Z' e))
      (a' : (degreeBelow deg (n + 1)).ι ⋙ Y ⟶ Z')
      (e : degreeInclusion deg (Nat.le_succ n) ⋙ Z' ≅ Z),
      IsReedyCofibration a' ∧ (∀ d, WeakEquivalence (f.app d.obj ≫ a'.app d)) ∧
      Functor.whiskerLeft (degreeInclusion deg (Nat.le_succ n)) a' ≫ e.hom = a := by
  have : IsDirect D := ⟨⟨deg, hdeg⟩⟩
  have hmono : ∀ {a b : D}, (a ⟶ b) → deg a ≤ deg b := by
    intro a b g
    rcases hdeg g with h | ⟨h, _⟩
    · exact h.le
    · exact (congrArg deg h).le
  let R := degreeBelow deg (n + 1)
  let Q : ObjectProperty R.FullSubcategory := fun e ↦ deg e.obj < n
  let F : Q.FullSubcategory ⥤ (degreeBelow deg n).FullSubcategory :=
    (degreeBelow deg n).lift (Q.ι ⋙ R.ι) (fun e ↦ e.property)
  have : F.Full := ⟨fun g ↦ ⟨⟨⟨g.hom⟩⟩, rfl⟩⟩
  have : F.Faithful := by
    constructor
    intro a b f g h
    apply InducedCategory.hom_ext
    apply InducedCategory.hom_ext
    exact congrArg (fun k : F.obj a ⟶ F.obj b ↦ k.hom) h
  have hinj : Function.Injective F.obj := by
    intro a b h
    apply ObjectProperty.FullSubcategory.ext
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun e : (degreeBelow deg n).FullSubcategory ↦ e.obj) h
  have hopen : ∀ {a : (degreeBelow deg n).FullSubcategory} (e : Q.FullSubcategory),
      (a ⟶ F.obj e) → ∃ e', F.obj e' = a := by
    intro a e g
    exact ⟨⟨⟨a.obj, lt_of_lt_of_le a.property (Nat.le_succ n)⟩, a.property⟩,
      ObjectProperty.FullSubcategory.ext rfl⟩
  obtain ⟨_, _, hOld⟩ := OpenFunctor.isReedyCofibration F hinj hopen ha
  obtain ⟨_, hRX⟩ := OpenDiagramSubcategory.isReedyCofibrant R
    (degreeBelow_isOpen deg hmono (n + 1)) X hX
  obtain ⟨_, hRY⟩ := OpenDiagramSubcategory.isReedyCofibrant R
    (degreeBelow_isOpen deg hmono (n + 1)) Y hY
  have : ∀ e, HasColimit (latchingDiagram (Q.ι ⋙ R.ι ⋙ Y) e) :=
    inferInstanceAs (∀ e, HasColimit (latchingDiagram (F ⋙ (degreeBelow deg n).ι ⋙ Y) e))
  have hmax : ∀ d, ¬ Q d → ∀ e (g : d ⟶ e), ∃ h : d = e, g = eqToHom h := by
    intro d hd e g
    rcases degreeCondition_fullSubcategory R deg hdeg g with h | h
    · have hd' : ¬ deg d.obj < n := hd
      have he : deg e.obj < n + 1 := e.property
      omega
    · exact h
  obtain ⟨Z', hLZ', a', eQ, ha', hw', hLeft⟩ :=
    ReedyLayer.conservation_layer Q hmax (fun e ↦ deg e.obj)
      (degreeCondition_fullSubcategory R deg hdeg) h5 h5t hRX hRY (Functor.whiskerLeft R.ι f)
      (fun e ↦ hf e.obj) (F ⋙ Z) (Functor.whiskerLeft F a) hOld (fun e ↦ hw (F.obj e))
  let I : (degreeBelow deg n).FullSubcategory ⥤ Q.FullSubcategory :=
    { obj := fun e ↦ ⟨⟨e.obj, lt_of_lt_of_le e.property (Nat.le_succ n)⟩, e.property⟩
      map := fun g ↦ ⟨⟨g.hom⟩⟩ }
  let e : degreeInclusion deg (Nat.le_succ n) ⋙ Z' ≅ Z := Functor.isoWhiskerLeft I eQ
  refine ⟨Z', hLZ', a', e, ha', hw', ?_⟩
  ext j
  exact congrArg (fun t ↦ t.app (I.obj j)) hLeft

/-- A chosen conservation step on a diagram category: a Reedy cofibration out of `Y`
whose composite with `f` is a pointwise weak equivalence. -/
structure ReedyConservationData {D : Type w} [SmallCategory D] {X Y : D ⥤ M}
    [∀ d, HasColimit (latchingDiagram Y d)] (f : X ⟶ Y) where
  middle : D ⥤ M
  hasLatching : ∀ d, HasColimit (latchingDiagram middle d)
  map : Y ⟶ middle
  reedy : letI := hasLatching; IsReedyCofibration map
  weak : ∀ d, WeakEquivalence (f.app d ≫ map.app d)

namespace ReedyConservationData

variable (h5 : CoproductCofibrationAxiom.{w} M) (h5t : TrivialCoproductAxiom.{w} M)
  {X Y : D ⥤ M} [∀ d, HasColimit (latchingDiagram X d)]
  [∀ d, HasColimit (latchingDiagram Y d)]
  (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
  (hf : ∀ e, IsIso ((weakEquivalences M).Q.map (f.app e)))
  [∀ n e, HasColimit (latchingDiagram ((degreeBelow deg n).ι ⋙ Y) e)]

/-- The chosen data on one degree truncation. -/
abbrev Stage (n : ℕ) := ReedyConservationData (Functor.whiskerLeft (degreeBelow deg n).ι f)

/-- Compatibility of adjacent stages. -/
structure Compatible {n : ℕ} (A : Stage deg f n) (B : Stage deg f (n + 1)) where
  iso : degreeInclusion deg (Nat.le_succ n) ⋙ B.middle ≅ A.middle
  left : Functor.whiskerLeft (degreeInclusion deg (Nat.le_succ n)) B.map ≫ iso.hom = A.map

include hdeg h5 h5t hX hY hf in
/-- Every stage has a compatible successor. -/
theorem exists_next {n : ℕ} (A : Stage deg f n) :
    ∃ B : Stage deg f (n + 1), Nonempty (Compatible deg f A B) := by
  have := A.hasLatching
  obtain ⟨Z, hLZ, a, e, ha, hw, hl⟩ := reedy_conservation_next_truncation
    deg hdeg h5 h5t hX hY f hf n A.middle A.map A.reedy A.weak
  exact ⟨⟨Z, hLZ, a, ha, hw⟩, ⟨⟨e, hl⟩⟩⟩

omit [∀ d, HasColimit (latchingDiagram X d)] in
include hdeg hY in
/-- The empty first truncation has a chosen stage. -/
theorem nonempty_zero : Nonempty (Stage deg f 0) := by
  have : IsDirect D := ⟨⟨deg, hdeg⟩⟩
  have hmono : ∀ {a b : D}, (a ⟶ b) → deg a ≤ deg b := by
    intro a b g
    rcases hdeg g with h | ⟨h, _⟩
    · exact h.le
    · exact (congrArg deg h).le
  obtain ⟨_, hRY⟩ := OpenDiagramSubcategory.isReedyCofibrant (degreeBelow deg 0)
    (degreeBelow_isOpen deg hmono 0) Y hY
  obtain ⟨hL, hR⟩ := isReedyCofibration_of_isIso (𝟙 ((degreeBelow deg 0).ι ⋙ Y)) hRY
  exact ⟨⟨_, hL, 𝟙 _, hR, fun e ↦ absurd e.property (Nat.not_lt_zero _)⟩⟩

/-- One tower of stages, each chosen relative to its predecessor. -/
noncomputable def tower : (n : ℕ) → Stage deg f n
  | 0 => Classical.choice (nonempty_zero deg hdeg hY f)
  | n + 1 => Classical.choose (exists_next deg hdeg h5 h5t hX hY f hf (tower n))

/-- The chosen comparison of each stage with its predecessor. -/
noncomputable def towerCompatibility (n : ℕ) :
    Compatible deg f (tower deg hdeg h5 h5t hX hY f hf n)
      (tower deg hdeg h5 h5t hX hY f hf (n + 1)) :=
  Classical.choice (Classical.choose_spec
    (exists_next deg hdeg h5 h5t hX hY f hf (tower deg hdeg h5 h5t hX hY f hf n)))

end ReedyConservationData

/-- **Lemma 7.2.1 for Reedy cofibrant diagrams.** Let `D` be a small direct category
and `f : X ⟶ Y` a map of Reedy cofibrant diagrams whose components are inverted in
`ho M`. There is a Reedy cofibration `a : Y ⟶ Z` with `f ≫ a` a pointwise weak
equivalence. Only CF1–CF5 are used. -/
theorem reedy_conservation_small [IsDirect D] (h5 : CoproductCofibrationAxiom.{w} M)
    (h5t : TrivialCoproductAxiom.{w} M) {X Y : D ⥤ M}
    [∀ d, HasColimit (latchingDiagram X d)] [∀ d, HasColimit (latchingDiagram Y d)]
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hf : ∀ e, IsIso ((weakEquivalences M).Q.map (f.app e))) :
    ∃ (Z : D ⥤ M) (_ : ∀ d, HasColimit (latchingDiagram Z d)) (a : Y ⟶ Z),
      IsReedyCofibration a ∧ ∀ d, WeakEquivalence (f.app d ≫ a.app d) := by
  obtain ⟨deg, hdeg⟩ := IsDirect.exists_deg (D := D)
  have hmono : ∀ {a b : D}, (a ⟶ b) → deg a ≤ deg b := by
    intro a b g
    rcases hdeg g with h | ⟨h, _⟩
    · exact h.le
    · exact (congrArg deg h).le
  have hStageY (n : ℕ) := OpenDiagramSubcategory.isReedyCofibrant (degreeBelow deg n)
    (degreeBelow_isOpen deg hmono n) Y hY
  have hLY : ∀ n e, HasColimit (latchingDiagram ((degreeBelow deg n).ι ⋙ Y) e) :=
    fun n ↦ (hStageY n).choose
  let A := ReedyConservationData.tower deg hdeg h5 h5t hX hY f hf
  let C := ReedyConservationData.towerCompatibility deg hdeg h5 h5t hX hY f hf
  let S (n : ℕ) := (A n).middle
  let step (n : ℕ) : degreeInclusion deg (Nat.le_succ n) ⋙ S (n + 1) ≅ S n := (C n).iso
  let a (n : ℕ) : (degreeBelow deg n).ι ⋙ Y ⟶ S n := (A n).map
  have ha : ∀ n, Functor.whiskerLeft (degreeInclusion deg (Nat.le_succ n)) (a (n + 1)) ≫
      (step n).hom = a n := fun n ↦ (C n).left
  let Z := DegreeDiagramGluing.diagram deg S step hmono
  let a' := DegreeDiagramGluing.lift deg S step hmono Y a ha
  have hRestricted (n : ℕ) :
      ∃ (_ : ∀ e, HasColimit (latchingDiagram ((degreeBelow deg n).ι ⋙ Z) e)),
        IsReedyCofibration (Functor.whiskerLeft (degreeBelow deg n).ι a') := by
    have := (A n).hasLatching
    have hA : IsReedyCofibration (a n) := (A n).reedy
    let e : (degreeBelow deg n).ι ⋙ Z ≅ S n :=
      DegreeDiagramGluing.restrictionIso deg S step hmono n
    obtain ⟨hL, hInv⟩ := isReedyCofibration_of_isIso e.inv hA.2.1
    refine ⟨hL, ?_⟩
    rw [show Functor.whiskerLeft (degreeBelow deg n).ι a' = a n ≫ e.inv by
      rw [← DegreeDiagramGluing.lift_restriction deg S step hmono Y a ha n]
      change Functor.whiskerLeft (degreeBelow deg n).ι a' =
        (Functor.whiskerLeft (degreeBelow deg n).ι a' ≫ e.hom) ≫ e.inv
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    exact hA.comp hInv
  choose hRC hR using hRestricted
  have hWhole (d : D) : ∃ (_ : HasColimit (latchingDiagram Z d)),
      IsCofibrant (latchingObj Z d) ∧ Cofibration (latchingMap Z d) := by
    let n := deg d + 1
    exact reedy_at_of_open_restriction (degreeBelow deg n) (degreeBelow_isOpen deg hmono n)
      Z ⟨d, Nat.lt_succ_self _⟩ ((hR n).2.1 _)
  choose hLZ hZ using hWhole
  have hReedy : IsReedyCofibration a' := by
    refine ⟨hY, hZ, fun d ↦ ?_⟩
    let n := deg d + 1
    let e : (degreeBelow deg n).FullSubcategory := ⟨d, Nat.lt_succ_self _⟩
    obtain ⟨Q, l, t, k, hQ, hl, ht, hk⟩ := (hR n).2.2 e
    obtain ⟨t', hQ', ht'⟩ := comparison_of_open_restriction (degreeBelow deg n)
      (degreeBelow_isOpen deg hmono n) a' e hQ ht
    exact ⟨Q, l, t', k, hQ', hl, ht', hk⟩
  refine ⟨Z, hLZ, a', hReedy, fun d ↦ ?_⟩
  let n := deg d + 1
  let e : (degreeBelow deg n).FullSubcategory := ⟨d, Nat.lt_succ_self _⟩
  have hfac : a'.app d = (a n).app e ≫
      (DegreeDiagramGluing.restrictionIso deg S step hmono n).inv.app e := by
    rw [← DegreeDiagramGluing.lift_restriction deg S step hmono Y a ha n]
    change a'.app d = (a'.app d ≫ _) ≫ _
    rw [Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
    exact (Category.comp_id _).symm
  rw [hfac, ← Category.assoc]
  have : WeakEquivalence (f.app e.obj ≫ (a n).app e) := (A n).weak e
  have := weakEquivalence_of_isIso
    ((DegreeDiagramGluing.restrictionIso deg S step hmono n).inv.app e)
  infer_instance

/-- **Conservation for direct diagrams (Theorem 9.7.1, direct case).** Let `M`
satisfy CF1–CF5 and let `D` be a small direct category. A map of `D`-diagrams whose
components are isomorphisms in `ho M` is an isomorphism in the homotopy category of
`D`-diagrams with the pointwise weak equivalences. Two out of six, saturation of `W`
and CF6 are not used. -/
theorem isIso_map_of_isIso_app_of_isDirect [IsDirect D]
    (h5 : CoproductCofibrationAxiom.{w} M) (h5t : TrivialCoproductAxiom.{w} M)
    {A B : PointwiseDiagram D M} (f : A ⟶ B)
    (h : ∀ d, IsIso ((weakEquivalences M).Q.map (NatTrans.app f d))) :
    IsIso ((weakEquivalences (PointwiseDiagram D M)).Q.map f) := by
  let L := (weakEquivalences M).Q
  let LD : (D ⥤ M) ⥤ (weakEquivalences (PointwiseDiagram D M)).Localization :=
    (weakEquivalences (PointwiseDiagram D M)).Q
  have hinv {P Q : D ⥤ M} (g : P ⟶ Q) (hg : ∀ e, WeakEquivalence (g.app e)) :
      IsIso (LD.map g) :=
    MorphismProperty.Q_inverts (weakEquivalences (PointwiseDiagram D M))
      (X := (P : PointwiseDiagram D M)) (Y := (Q : PointwiseDiagram D M)) g hg
  let f' : (A : D ⥤ M) ⟶ B := f
  change IsIso (LD.map f')
  obtain ⟨A', _, i, rA, hi, hrA, -⟩ := reedy_factorization_small h5
    ReedyDiagram.isReedyCofibrant_initial
    (initial.to (A : ReedyDiagram D M) : (⊥_ (ReedyDiagram D M) : D ⥤ M) ⟶ A)
  obtain ⟨B', _, a, rB, ha, hrB, hfac⟩ := reedy_factorization_small h5 hi.2.1 (rA ≫ f')
  have haW (d : D) : IsIso (L.map (a.app d)) := by
    have : IsIso (L.map (a.app d ≫ rB.app d)) := by
      rw [← NatTrans.comp_app, hfac, NatTrans.comp_app, L.map_comp]
      have := Localization.inverts L _ _ (hrA d).mem
      have := h d
      infer_instance
    rw [L.map_comp] at this
    have := Localization.inverts L _ _ (hrB d).mem
    exact IsIso.of_isIso_comp_right (L.map (a.app d)) (L.map (rB.app d))
  obtain ⟨Z, _, b, hb, hab⟩ := reedy_conservation_small h5 h5t hi.2.1 ha.2.1 a haW
  have hbW (d : D) : IsIso (L.map (b.app d)) := by
    have : IsIso (L.map (a.app d ≫ b.app d)) := Localization.inverts L _ _ (hab d).mem
    rw [L.map_comp] at this
    exact IsIso.of_isIso_comp_left (L.map (a.app d)) (L.map (b.app d))
  obtain ⟨Z', _, c, -, hbc⟩ := reedy_conservation_small h5 h5t ha.2.1 hb.2.1 b hbW
  have h₁ : IsIso (LD.map a ≫ LD.map b) := by
    rw [← LD.map_comp]
    exact hinv _ hab
  have h₂ : IsIso (LD.map b ≫ LD.map c) := by
    rw [← LD.map_comp]
    exact hinv _ hbc
  have := isIso_of_isIso_comp_of_isIso_comp (LD.map a) (LD.map b) (LD.map c)
  have : IsIso (LD.map a) := IsIso.of_isIso_comp_right (LD.map a) (LD.map b)
  have : IsIso (LD.map rB) := hinv _ hrB
  have : IsIso (LD.map rA) := hinv _ hrA
  have : IsIso (LD.map rA ≫ LD.map f') := by
    rw [← LD.map_comp, ← hfac, LD.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (LD.map rA) (LD.map f')

end ABCCofibrations
