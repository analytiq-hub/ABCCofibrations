/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedBase
public import ABCCofibrations.ZigzagShift
public import ABCCofibrations.DegreeColimits

/-! # The telescope of a restricted diagram presents a strict sequence

Let `X` be a restricted Reedy cofibrant diagram on `T(E)` with base diagram
`Xb = Lan_pr X`. Let `Yₙ = colim_{E^{≤ n}} Xb` be the strict sequence of truncated
colimits (`baseSeq`). The cocone `X (σ, z) ⟶ Xb σ ⟶ Y_{index z}` induces, by the
universal property of `Lan_π X`, a map of zigzags
`r : Lan_π X ⟶ proj^* Y` (`toBaseSeq`). Assuming T3c, it is a levelwise weak
equivalence (`weakEquivalence_toBaseSeq`): over `a n` it is the colimit map of
the unit (a levelwise weak equivalence by step 3) on `E^{≤ n}`, and over `b n` it
follows from the right legs by two out of three. So the telescope of `X` is the
telescope of the strict sequence `Y`. CF6 is not used.

This is step 4 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Telescoped

variable {E : Type} [SmallCategory E] {deg : E → ℕ}

section Column

variable (n : ℕ)

/-- Objects over `a n` lie in the column over `a n`. -/
theorem eq_of_comma_a' (j : CostructuredArrow (proj deg) (Zigzag.a n)) :
    j.left.obj.2 = Zigzag.a n := by
  have h : Zigzag.Le j.left.obj.2 (Zigzag.a n) := leOfHom j.hom
  generalize j.left.obj.2 = x at h ⊢
  cases h
  rfl

/-- The column `E^{≤ n} ⥤ (π ↓ a n)`. -/
def column : (degreeBelow deg (n + 1)).FullSubcategory ⥤ CostructuredArrow (proj deg) (Zigzag.a n)
    where
  obj σ := CostructuredArrow.mk (Y := withZ σ.obj (Zigzag.a n) (Nat.le_of_lt_succ σ.property))
    (𝟙 (Zigzag.a n))
  map g := CostructuredArrow.homMk (mkHom g.hom le_rfl) (Subsingleton.elim _ _)
  map_id _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' rfl
  map_comp _ _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' rfl

instance : (column (deg := deg) n).Faithful where
  map_injective {_ _} f g h := by
    apply ObjectProperty.hom_ext
    exact congrArg (fun k ↦ k.left.hom.1) h

instance : (column (deg := deg) n).Full where
  map_surjective {_ _} g := ⟨ObjectProperty.homMk g.left.hom.1, by
    apply CostructuredArrow.hom_ext
    exact hom_ext' rfl⟩

theorem column_injective (σ τ : (degreeBelow deg (n + 1)).FullSubcategory)
    (h : (column n).obj σ = (column n).obj τ) : σ = τ := by
  have h₁ := congrArg (fun k ↦ k.left.obj.1) h
  exact ObjectProperty.FullSubcategory.ext h₁

theorem column_surjective (j : CostructuredArrow (proj deg) (Zigzag.a n)) :
    ∃ σ, (column (deg := deg) n).obj σ = j := by
  have hz := eq_of_comma_a' n j
  obtain ⟨⟨⟨x, z⟩, hx⟩, ⟨⟨⟩⟩, f⟩ := j
  dsimp at hz
  subst hz
  refine ⟨⟨x, Nat.lt_succ_of_le hx⟩, ?_⟩
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  rfl

instance : (column (deg := deg) n).EssSurj where
  mem_essImage j := by
    obtain ⟨σ, rfl⟩ := column_surjective n j
    exact ⟨σ, ⟨Iso.refl _⟩⟩

instance : (column (deg := deg) n).Final := by
  have : (column (deg := deg) n).IsEquivalence := { }
  exact Functor.final_of_isRightAdjoint _

end Column

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

section Sequence

variable (X : Telescoped deg ⥤ M) [(toBase deg).HasPointwiseLeftKanExtension X]
  [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ (toBase deg).leftKanExtension X)]

/-- The strict sequence `Yₙ = colim_{E^{≤ n}} Xb` of truncated colimits of the base. -/
noncomputable def baseSeq : ℕ ⥤ M :=
  Zigzag.succFunctor ⋙ degreeColimits deg ((toBase deg).leftKanExtension X)

/-- The inclusion of `σ` into `colim_{E^{≤ n}} Xb`. -/
noncomputable def baseSeqι (σ : E) (n : ℕ) (h : deg σ ≤ n) :
    ((toBase deg).leftKanExtension X).obj σ ⟶ (baseSeq X).obj n :=
  colimit.ι ((degreeBelow deg (n + 1)).ι ⋙ (toBase deg).leftKanExtension X)
    ⟨σ, Nat.lt_succ_of_le h⟩

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
theorem baseSeqι_naturality {σ τ : E} (g : σ ⟶ τ) (n : ℕ) (hσ : deg σ ≤ n) (hτ : deg τ ≤ n) :
    ((toBase deg).leftKanExtension X).map g ≫ baseSeqι X τ n hτ = baseSeqι X σ n hσ :=
  colimit.w ((degreeBelow deg (n + 1)).ι ⋙ (toBase deg).leftKanExtension X)
    (ObjectProperty.homMk g :
      (⟨σ, Nat.lt_succ_of_le hσ⟩ : (degreeBelow deg (n + 1)).FullSubcategory) ⟶
        ⟨τ, Nat.lt_succ_of_le hτ⟩)

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
theorem baseSeqι_map (σ : E) {n m : ℕ} (h : deg σ ≤ n) (hnm : n ≤ m) :
    baseSeqι X σ n h ≫ (baseSeq X).map (homOfLE hnm) = baseSeqι X σ m (h.trans hnm) :=
  ι_degreeColimitMap deg _ _ _

/-- The cocone `X (σ, z) ⟶ Xb σ ⟶ Y_{index z}`. -/
noncomputable def toBaseSeqCocone : X ⟶ proj deg ⋙ Zigzag.proj ⋙ baseSeq X where
  app t := ((toBase deg).leftKanExtensionUnit X).app t ≫ baseSeqι X t.obj.1 _ t.property
  naturality {s t} f := by
    have hnat := ((toBase deg).leftKanExtensionUnit X).naturality f
    have hle : Zigzag.index s.obj.2 ≤ Zigzag.index t.obj.2 := Zigzag.index_mono (leOfHom f.hom.2)
    have hmap : (proj deg ⋙ Zigzag.proj ⋙ baseSeq X).map f = (baseSeq X).map (homOfLE hle) := by
      change (baseSeq X).map (Zigzag.proj.map ((proj deg).map f)) = _
      rw [Subsingleton.elim (Zigzag.proj.map ((proj deg).map f)) (homOfLE hle)]
    rw [hmap, Category.assoc, baseSeqι_map, ← Category.assoc, hnat, Category.assoc]
    congr 1
    exact baseSeqι_naturality X f.hom.1 _ _ _

variable [(proj deg).HasPointwiseLeftKanExtension X]

/-- The map of zigzags `Lan_π X ⟶ proj^* Y`. -/
noncomputable def toBaseSeq : (proj deg).leftKanExtension X ⟶ Zigzag.proj ⋙ baseSeq X :=
  ((proj deg).leftKanExtension X).descOfIsLeftKanExtension ((proj deg).leftKanExtensionUnit X)
    (Zigzag.proj ⋙ baseSeq X) (toBaseSeqCocone X)

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
theorem toBaseSeq_fac (t : Telescoped deg) :
    ((proj deg).leftKanExtensionUnit X).app t ≫ (toBaseSeq X).app ((proj deg).obj t) =
      (toBaseSeqCocone X).app t :=
  Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ t

end Sequence

/-- **The telescope presents the strict sequence.** Assume T3c. For a restricted
Reedy cofibrant diagram on `T(E)` with Reedy cofibrant base, the map
`Lan_π X ⟶ proj^* Y` is a levelwise weak equivalence. Only CF5 and two out of six
are used beyond CF1–CF4. -/
theorem weakEquivalence_toBaseSeq (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M)
    (hdeg : ∀ {x y : E} (f : x ⟶ y), deg x < deg y ∨ ∃ h : x = y, f = eqToHom h)
    (X : Telescoped deg ⥤ M) [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X)
    (hZ : ∀ {s t : Telescoped deg} (f : s ⟶ t), s.obj.1 = t.obj.1 → WeakEquivalence (X.map f))
    [(toBase deg).HasPointwiseLeftKanExtension X] [(proj deg).HasPointwiseLeftKanExtension X]
    [∀ x, HasColimit (latchingDiagram ((toBase deg).leftKanExtension X) x)]
    (hXb : IsReedyCofibrant ((toBase deg).leftKanExtension X))
    [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ (toBase deg).leftKanExtension X)]
    (z : Zigzag) : WeakEquivalence ((toBaseSeq X).app z) := by
  have hmono : ∀ {a b : E}, (a ⟶ b) → deg a ≤ deg b := fun f ↦ by
    rcases hdeg f with h | ⟨h, _⟩
    · exact h.le
    · exact (congrArg deg h).le
  let L := (proj deg).leftKanExtension X
  let Xb := (toBase deg).leftKanExtension X
  have hunit := weakEquivalence_baseUnit hdeg h5 h5t h26 hT X hX hZ
  -- Over `a n`.
  have ha (n : ℕ) : WeakEquivalence ((toBaseSeq X).app (Zigzag.a n)) := by
    let D := CostructuredArrow.proj (proj deg) (Zigzag.a n) ⋙ X
    let ψ := column (deg := deg) n
    let B := degreeBelow deg (n + 1)
    let θ : ψ ⋙ D ⟶ B.ι ⋙ Xb :=
      { app := fun σ ↦ ((toBase deg).leftKanExtensionUnit X).app
          (withZ σ.obj (Zigzag.a n) (Nat.le_of_lt_succ σ.property))
        naturality := fun σ τ g ↦
          ((toBase deg).leftKanExtensionUnit X).naturality ((ψ.map g).left) }
    have hθ (σ : B.FullSubcategory) : WeakEquivalence (θ.app σ) := hunit _
    obtain ⟨_, hD⟩ := isReedyCofibrant_comma (proj deg) (tdeg deg) (fun f ↦ tdeg_cond hdeg f) X
      (d₂ := Zigzag.a n) hX
    obtain ⟨_, hψD⟩ := OpenEmbedding.isReedyCofibrant ψ (column_injective n)
      (fun σ _ ↦ column_surjective n _) D hD
    obtain ⟨_, hB⟩ := OpenDiagramSubcategory.isReedyCofibrant B (degreeBelow_isOpen deg hmono _)
      Xb hXb
    have hdegB : ∀ {a b : B.FullSubcategory} (f : a ⟶ b),
        deg a.obj < deg b.obj ∨ ∃ h : a = b, f = eqToHom h :=
      fun f ↦ degreeCondition_fullSubcategory B deg hdeg f
    have : HasColimit (ψ ⋙ D) := Functor.Final.comp_hasColimit ψ
    obtain ⟨_, _, hcθ⟩ := reedyCofibrant_colimMap_weakEquivalence_bounded h5 h5t (n + 1)
      B.FullSubcategory (fun σ ↦ deg σ.obj) hdegB (fun σ ↦ σ.property) _ _ θ hψD hB hθ
    have hpre : IsIso (colimit.pre D ψ) := Functor.Final.colimit_pre_isIso _
    have heq : colimit.pre D ψ ≫ ((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.a n)).inv ≫
        (toBaseSeq X).app (Zigzag.a n) = colimMap θ := by
      apply colimit.hom_ext
      intro σ
      rw [colimit.ι_pre_assoc, Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc, ι_colimMap]
      rw [show L.map ((column (deg := deg) n).obj σ).hom = 𝟙 _ from L.map_id _, Category.id_comp]
      exact toBaseSeq_fac X ((column (deg := deg) n).obj σ).left
    have h1 : WeakEquivalence (colimit.pre D ψ ≫
        ((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.a n)).inv ≫
          (toBaseSeq X).app (Zigzag.a n)) := by
      rw [heq]
      exact hcθ
    have := weakEquivalence_of_isIso (colimit.pre D ψ)
    have h2 := weakEquivalence_of_precomp (colimit.pre D ψ)
      (((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.a n)).inv ≫
        (toBaseSeq X).app (Zigzag.a n))
    have := weakEquivalence_of_isIso
      ((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.a n)).inv
    exact weakEquivalence_of_precomp
      ((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.a n)).inv _
  cases z with
  | a n => exact ha n
  | b n =>
    have hnat := (toBaseSeq X).naturality (homOfLE (Zigzag.a_succ_le_b n))
    have hid : (Zigzag.proj ⋙ baseSeq X).map (homOfLE (Zigzag.a_succ_le_b n)) = 𝟙 _ := by
      change (baseSeq X).map (𝟙 (n + 1)) = _
      exact (baseSeq X).map_id _
    rw [hid, Category.comp_id] at hnat
    have hr := weakEquivalence_lan_map_right h5 h5t h26 hdeg X hX hZ n
    have := ha (n + 1)
    exact weakEquivalence_of_precomp_of_fac hnat

end Telescoped

end ABCCofibrations
