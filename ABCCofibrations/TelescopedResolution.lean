/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ReedyBoundedKan
public import ABCCofibrations.ZigzagDiagrams

/-! # Telescoped direct categories

Let `E` be a small direct category with degree `deg`. Its *telescope* `T(E)` is
the full subcategory of `E × Z` on the pairs `(x, z)` with `deg x ≤ index z`,
where `Z` is the zigzag `a 0 → b 0 ← a 1 → ⋯` and `index (a n) = n`,
`index (b n) = n + 1`. Equivalently, it is the Grothendieck construction of
`z ↦ E^{≤ index z}`.

`T(E)` is direct, and the projection `π : T(E) ⥤ Z` has comma categories of
bounded degree. Hence (`Telescoped.exists_colimit`), the colimit of a Reedy
cofibrant `T(E)`-diagram `X` exists and is cofibrant, using CF1–CF4 and CF5 but
not CF6: it is the telescope, the colimit over `Z` of the Reedy cofibrant left
Kan extension `Lan_π X`, whose values are colimits over bounded truncations of
`E`. This is property P2 (tameness, existence part) of
`docs/mathematics/homotopy-colimits-without-cf6.md` (§4).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

/-! ### Colimits of left Kan extensions -/

section KanColimit

variable {C D H : Type*} [Category C] [Category D] [Category H] {L : C ⥤ D} {F : C ⥤ H}
  (F' : D ⥤ H) (α : F ⟶ L ⋙ F') [F'.IsLeftKanExtension α]

/-- A colimit cocone of a left Kan extension `F'` of `F` along `L` restricts to a
colimit cocone of `F`. -/
noncomputable def isColimitOfIsLeftKanExtension {c : Cocone F'} (hc : IsColimit c) :
    IsColimit (Cocone.mk c.pt (α ≫ Functor.whiskerLeft L c.ι)) where
  desc s := hc.desc (F'.coconeOfIsLeftKanExtension α s)
  fac s j := by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc, hc.fac]
    exact F'.descOfIsLeftKanExtension_fac_app α ((Functor.const D).obj s.pt) s.ι j
  uniq s m hm := hc.hom_ext fun d ↦ by
    rw [hc.fac]
    have : c.ι ≫ (Functor.const D).map m =
        F'.descOfIsLeftKanExtension α ((Functor.const D).obj s.pt) s.ι := by
      apply F'.hom_ext_of_isLeftKanExtension α
      ext j
      simpa using hm j
    exact congr_app this d

end KanColimit

/-! ### Products of direct categories -/

theorem degreeCondition_prod {A B : Type*} [Category A] [Category B] (dA : A → ℕ) (dB : B → ℕ)
    (hA : ∀ {x y : A} (f : x ⟶ y), dA x < dA y ∨ ∃ h : x = y, f = eqToHom h)
    (hB : ∀ {x y : B} (f : x ⟶ y), dB x < dB y ∨ ∃ h : x = y, f = eqToHom h)
    (hmB : ∀ {x y : B}, (x ⟶ y) → dB x ≤ dB y)
    {p q : A × B} (f : p ⟶ q) :
    dA p.1 + dB p.2 < dA q.1 + dB q.2 ∨ ∃ h : p = q, f = eqToHom h := by
  rcases hA f.1 with h₁ | ⟨h₁, e₁⟩
  · exact Or.inl (by have := hmB f.2; omega)
  · rcases hB f.2 with h₂ | ⟨h₂, e₂⟩
    · exact Or.inl (by rw [h₁]; omega)
    · right
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨q₁, q₂⟩ := q
      dsimp at h₁ h₂ e₁ e₂
      subst h₁ h₂
      refine ⟨rfl, ?_⟩
      ext
      · simpa using e₁
      · simpa using e₂

theorem Zigzag.deg_mono {x y : Zigzag} (h : x ⟶ y) : Zigzag.deg x ≤ Zigzag.deg y := by
  rcases Zigzag.eq_or_deg_lt (leOfHom h) with rfl | h
  · exact le_rfl
  · exact h.le

/-! ### Diagrams over the zigzag with bounded fibres

Let `π : Q ⥤ Z` be a functor from a small direct category whose comma categories
have bounded degree. Colimits of Reedy cofibrant `Q`-diagrams are telescopes:
they are colimits over `Z` of the Reedy cofibrant left Kan extensions along `π`.
This covers the telescope `T(E)` and each comma category of `T(E) ⥤ D`. -/

namespace TameOverZigzag

variable {Q : Type} [SmallCategory Q] (dQ : Q → ℕ) (π : Q ⥤ Zigzag)
  (hdQ : ∀ {s t : Q} (f : s ⟶ t), dQ s < dQ t ∨ ∃ h : s = t, f = eqToHom h)
  (hπ : ∀ z (j : CostructuredArrow π z), dQ j.left < Zigzag.index z + 2)

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

include hdQ hπ

/-- The left Kan extension along `π` of a Reedy cofibrant diagram exists and is
Reedy cofibrant. Only CF5(1) is used beyond CF1–CF4. -/
theorem reedyCofibrant_lan (h5 : CoproductCofibrationAxiom.{0} M) (X : Q ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X) :
    ∃ (_ : π.HasPointwiseLeftKanExtension X)
      (_ : ∀ z, HasColimit (latchingDiagram (π.leftKanExtension X) z)),
      IsReedyCofibrant (π.leftKanExtension X) :=
  reedyCofibrant_leftKanExtension_reedy_bounded π h5 dQ hdQ (fun z ↦ ⟨_, hπ z⟩) X hX

/-- **Tameness (P2, existence).** The colimit of a Reedy cofibrant `Q`-diagram
exists and is cofibrant. Only CF5(1) is used beyond CF1–CF4. -/
theorem exists_colimit (h5 : CoproductCofibrationAxiom.{0} M) (X : Q ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X) :
    ∃ _ : HasColimit X, IsCofibrant (colimit X) := by
  obtain ⟨_, _, hR⟩ := reedyCofibrant_lan dQ π hdQ hπ h5 X hX
  obtain ⟨_, hC⟩ := Zigzag.exists_colimit h5 _ hR
  let hc := isColimitOfIsLeftKanExtension (π.leftKanExtension X) (π.leftKanExtensionUnit X)
    (colimit.isColimit _)
  have : HasColimit X := ⟨⟨⟨_, hc⟩⟩⟩
  refine ⟨this, ?_⟩
  let e : colimit X ≅ colimit (π.leftKanExtension X) :=
    (colimit.isColimit X).coconePointUniqueUpToIso hc
  have := cofibration_of_isIso e.inv
  exact cofibrant_target e.inv

omit hdQ hπ [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
/-- The telescope comparison `colim (Lan_π X) ≅ colim X` is natural. -/
theorem colimMap_eq_lan {X Y : Q ⥤ M} (f : X ⟶ Y)
    [π.HasPointwiseLeftKanExtension X] [π.HasPointwiseLeftKanExtension Y]
    [HasColimit X] [HasColimit Y] [HasColimit (π.leftKanExtension X)]
    [HasColimit (π.leftKanExtension Y)] :
    colimMap f = ((π.leftKanExtension X).colimitIsoOfIsLeftKanExtension
        (π.leftKanExtensionUnit X)).inv ≫ colimMap (pointwiseLeftKanMap π f) ≫
      ((π.leftKanExtension Y).colimitIsoOfIsLeftKanExtension
        (π.leftKanExtensionUnit Y)).hom := by
  rw [← Category.assoc, ← Iso.comp_inv_eq]
  apply colimit.hom_ext
  intro t
  simp only [ι_colimMap_assoc, Functor.ι_colimitIsoOfIsLeftKanExtension_inv,
    Functor.ι_colimitIsoOfIsLeftKanExtension_inv_assoc, ι_colimMap]
  exact ((reassoc_of% (pointwiseLeftKanMap_unit π f t)) _).symm

/-- **Tameness (P2, cofibrations).** The colimit of a Reedy cofibration of
`Q`-diagrams is a cofibration. Only CF5(1) is used beyond CF1–CF4. -/
theorem cofibration_colimMap (h5 : CoproductCofibrationAxiom.{0} M) {X Y : Q ⥤ M}
    [∀ t, HasColimit (latchingDiagram X t)] [∀ t, HasColimit (latchingDiagram Y t)]
    {f : X ⟶ Y} (hf : IsReedyCofibration f) :
    ∃ (_ : HasColimit X) (_ : HasColimit Y), Cofibration (colimMap f) := by
  obtain ⟨_, _, _, _, hLf⟩ := reedyCofibration_pointwiseLeftKanMap_reedy_bounded π h5
    dQ hdQ (fun z ↦ ⟨_, hπ z⟩) hf
  obtain ⟨_, _, hc⟩ := Zigzag.cofibration_colimMap h5 (pointwiseLeftKanMap π f) hLf
  obtain ⟨_, hCX⟩ := exists_colimit dQ π hdQ hπ h5 X hf.1
  obtain ⟨_, hCY⟩ := exists_colimit dQ π hdQ hπ h5 Y hf.2.1
  obtain ⟨_, hCLY⟩ := Zigzag.exists_colimit h5 _ hLf.2.1
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [colimMap_eq_lan π f]
  have := cofibration_of_isIso ((π.leftKanExtension X).colimitIsoOfIsLeftKanExtension
    (π.leftKanExtensionUnit X)).inv
  have := cofibration_of_isIso ((π.leftKanExtension Y).colimitIsoOfIsLeftKanExtension
    (π.leftKanExtensionUnit Y)).hom
  infer_instance

/-- **Tameness (P2, weak equivalences).** The colimit of a levelwise weak
equivalence of Reedy cofibrant `Q`-diagrams is a weak equivalence. Only CF5 is
used beyond CF1–CF4. -/
theorem weakEquivalence_colimMap (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M) {X Y : Q ⥤ M}
    [∀ t, HasColimit (latchingDiagram X t)] [∀ t, HasColimit (latchingDiagram Y t)]
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hw : ∀ t, WeakEquivalence (f.app t)) :
    ∃ (_ : HasColimit X) (_ : HasColimit Y), WeakEquivalence (colimMap f) := by
  obtain ⟨_, _, hRX⟩ := reedyCofibrant_lan dQ π hdQ hπ h5 X hX
  obtain ⟨_, _, hRY⟩ := reedyCofibrant_lan dQ π hdQ hπ h5 Y hY
  obtain ⟨_, _, hLw⟩ := reedyCofibrant_pointwiseLeftKanMap_weakEquivalence_bounded π h5
    h5t dQ hdQ (fun z ↦ ⟨_, hπ z⟩) hX hY f hw
  obtain ⟨_, _, hc⟩ := Zigzag.weakEquivalence_colimMap h5 h5t (pointwiseLeftKanMap π f)
    hRX hRY hLw
  obtain ⟨_, -⟩ := exists_colimit dQ π hdQ hπ h5 X hX
  obtain ⟨_, -⟩ := exists_colimit dQ π hdQ hπ h5 Y hY
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [colimMap_eq_lan π f]
  have := weakEquivalence_of_isIso ((π.leftKanExtension X).colimitIsoOfIsLeftKanExtension
    (π.leftKanExtensionUnit X)).inv
  have := weakEquivalence_of_isIso ((π.leftKanExtension Y).colimitIsoOfIsLeftKanExtension
    (π.leftKanExtensionUnit Y)).hom
  infer_instance

end TameOverZigzag

/-! ### The telescope of a direct category -/

variable {E : Type} [SmallCategory E] (deg : E → ℕ)

/-- The pairs `(x, z)` with `deg x ≤ index z`. -/
def telescopedProp : ObjectProperty (E × Zigzag) := fun p ↦ deg p.1 ≤ Zigzag.index p.2

/-- The telescope `T(E)`. -/
abbrev Telescoped := (telescopedProp deg).FullSubcategory

namespace Telescoped

/-- The projection `π : T(E) ⥤ Z`. -/
def proj : Telescoped deg ⥤ Zigzag := (telescopedProp deg).ι ⋙ CategoryTheory.Prod.snd E Zigzag

/-- The projection `T(E) ⥤ E`. -/
def toBase : Telescoped deg ⥤ E := (telescopedProp deg).ι ⋙ CategoryTheory.Prod.fst E Zigzag

/-- The degree of `T(E)`. -/
def tdeg (t : Telescoped deg) : ℕ := deg t.obj.1 + Zigzag.deg t.obj.2

variable {deg}

/-- Objects over `z` have degree below `index z + 2`. -/
theorem tdeg_lt_of_hom {t : Telescoped deg} {z : Zigzag} (h : (proj deg).obj t ⟶ z) :
    tdeg deg t < Zigzag.index z + 2 := by
  have h₁ : deg t.obj.1 ≤ Zigzag.index t.obj.2 := t.property
  have h₂ : Zigzag.index t.obj.2 ≤ Zigzag.index z :=
    Zigzag.index_mono (leOfHom (h : t.obj.2 ⟶ z))
  have h₃ := Zigzag.deg_lt_two t.obj.2
  unfold tdeg
  omega

/-- The comma categories of `π` have bounded degree. -/
theorem tdeg_comma_lt (z : Zigzag) (j : CostructuredArrow (proj deg) z) :
    tdeg deg j.left < Zigzag.index z + 2 :=
  tdeg_lt_of_hom j.hom

variable (hdeg : ∀ {x y : E} (f : x ⟶ y), deg x < deg y ∨ ∃ h : x = y, f = eqToHom h)
include hdeg

theorem tdeg_cond {s t : Telescoped deg} (f : s ⟶ t) :
    tdeg deg s < tdeg deg t ∨ ∃ h : s = t, f = eqToHom h :=
  degreeCondition_fullSubcategory (telescopedProp deg)
    (fun p : E × Zigzag ↦ deg p.1 + Zigzag.deg p.2)
    (fun g ↦ degreeCondition_prod deg Zigzag.deg hdeg (fun g ↦ Zigzag.deg_cond g)
      (fun g ↦ Zigzag.deg_mono g) g) f

theorem isDirect : IsDirect (Telescoped deg) := ⟨⟨tdeg deg, fun f ↦ tdeg_cond hdeg f⟩⟩

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- The left Kan extension along `π` of a Reedy cofibrant `T(E)`-diagram exists
and is Reedy cofibrant. -/
theorem reedyCofibrant_lan (h5 : CoproductCofibrationAxiom.{0} M) (X : Telescoped deg ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X) :
    ∃ (_ : (proj deg).HasPointwiseLeftKanExtension X)
      (_ : ∀ z, HasColimit (latchingDiagram ((proj deg).leftKanExtension X) z)),
      IsReedyCofibrant ((proj deg).leftKanExtension X) :=
  TameOverZigzag.reedyCofibrant_lan (tdeg deg) (proj deg) (tdeg_cond hdeg) tdeg_comma_lt h5 X hX

/-- **Tameness (P2, existence)** for `T(E)`. -/
theorem exists_colimit (h5 : CoproductCofibrationAxiom.{0} M) (X : Telescoped deg ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X) :
    ∃ _ : HasColimit X, IsCofibrant (colimit X) :=
  TameOverZigzag.exists_colimit (tdeg deg) (proj deg) (tdeg_cond hdeg) tdeg_comma_lt h5 X hX

/-- **Tameness (P2, cofibrations)** for `T(E)`. -/
theorem cofibration_colimMap (h5 : CoproductCofibrationAxiom.{0} M) {X Y : Telescoped deg ⥤ M}
    [∀ t, HasColimit (latchingDiagram X t)] [∀ t, HasColimit (latchingDiagram Y t)]
    {f : X ⟶ Y} (hf : IsReedyCofibration f) :
    ∃ (_ : HasColimit X) (_ : HasColimit Y), Cofibration (colimMap f) :=
  TameOverZigzag.cofibration_colimMap (tdeg deg) (proj deg) (tdeg_cond hdeg) tdeg_comma_lt h5 hf

/-- **Tameness (P2, weak equivalences)** for `T(E)`. -/
theorem weakEquivalence_colimMap (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M) {X Y : Telescoped deg ⥤ M}
    [∀ t, HasColimit (latchingDiagram X t)] [∀ t, HasColimit (latchingDiagram Y t)]
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hw : ∀ t, WeakEquivalence (f.app t)) :
    ∃ (_ : HasColimit X) (_ : HasColimit Y), WeakEquivalence (colimMap f) :=
  TameOverZigzag.weakEquivalence_colimMap (tdeg deg) (proj deg) (tdeg_cond hdeg) tdeg_comma_lt
    h5 h5t hX hY f hw

/-! ### Relative colimits along `T(E) ⥤ E ⥤ D` (P3)

For `p : E ⥤ D`, let `q = toBase ⋙ p : T(E) ⥤ D`. Each comma category `(q ↓ d)`
maps to `Z` with comma categories of bounded degree, so it is tame as well. Hence
Theorem 9.4.2(1)(a)–(c) hold for `q`, using CF5 but not CF6. -/

section Relative

variable {D : Type} [SmallCategory D] (p : E ⥤ D)

/-- The composite `q : T(E) ⥤ E ⥤ D`. -/
abbrev q : Telescoped deg ⥤ D := toBase deg ⋙ p

omit hdeg in
/-- The comma categories of `(q ↓ d) ⥤ Z` have bounded degree. -/
theorem comma_tdeg_lt (d : D) (z : Zigzag)
    (j : CostructuredArrow (CostructuredArrow.proj (q (deg := deg) p) d ⋙ proj deg) z) :
    tdeg deg j.left.left < Zigzag.index z + 2 :=
  tdeg_lt_of_hom j.hom

/-- **Theorem 9.4.2(1)(a)** for `q`: the pointwise left Kan extension of a Reedy
cofibrant `T(E)`-diagram exists and is pointwise cofibrant. -/
theorem reedyCofibrant_leftKanExtension_q (h5 : CoproductCofibrationAxiom.{0} M)
    (X : Telescoped deg ⥤ M) [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X) :
    ∃ (_ : (q (deg := deg) p).HasPointwiseLeftKanExtension X),
      ∀ d, IsCofibrant (((q (deg := deg) p).leftKanExtension X).obj d) := by
  have key (d : D) : ∃ (_ : HasColimit (CostructuredArrow.proj (q (deg := deg) p) d ⋙ X)),
      IsCofibrant (colimit (CostructuredArrow.proj (q (deg := deg) p) d ⋙ X)) := by
    obtain ⟨_, h⟩ := isReedyCofibrant_comma (q (deg := deg) p) (tdeg deg)
      (fun f ↦ tdeg_cond hdeg f) X (d₂ := d) hX
    exact TameOverZigzag.exists_colimit (fun j ↦ tdeg deg j.left)
      (CostructuredArrow.proj (q (deg := deg) p) d ⋙ proj deg)
      (hdeg_comma (q (deg := deg) p) (tdeg deg) (fun f ↦ tdeg_cond hdeg f))
      (comma_tdeg_lt p d) h5 _ h
  have hK : (q (deg := deg) p).HasPointwiseLeftKanExtension X := fun d ↦ (key d).fst
  refine ⟨hK, fun d ↦ ?_⟩
  have := (key d).snd
  have := cofibration_of_isIso ((q (deg := deg) p).leftKanExtensionObjIsoColimit X d).inv
  exact cofibrant_target ((q (deg := deg) p).leftKanExtensionObjIsoColimit X d).inv

/-- **Theorem 9.4.2(1)(b)** for `q`: the left Kan extension of a Reedy cofibration
is a pointwise cofibration. -/
theorem cofibration_pointwiseLeftKanMap_q (h5 : CoproductCofibrationAxiom.{0} M)
    {X Y : Telescoped deg ⥤ M} [∀ t, HasColimit (latchingDiagram X t)]
    [∀ t, HasColimit (latchingDiagram Y t)] {f : X ⟶ Y} (hf : IsReedyCofibration f) :
    ∃ (_ : (q (deg := deg) p).HasPointwiseLeftKanExtension X)
      (_ : (q (deg := deg) p).HasPointwiseLeftKanExtension Y),
      ∀ d, Cofibration ((pointwiseLeftKanMap (q (deg := deg) p) f).app d) := by
  obtain ⟨hKX, hX⟩ := reedyCofibrant_leftKanExtension_q hdeg p h5 X hf.1
  obtain ⟨hKY, hY⟩ := reedyCofibrant_leftKanExtension_q hdeg p h5 Y hf.2.1
  refine ⟨hKX, hKY, fun d ↦ ?_⟩
  obtain ⟨_, _, hComma⟩ := isReedyCofibration_comma (q (deg := deg) p) (tdeg deg)
    (fun f ↦ tdeg_cond hdeg f) (d₂ := d) hf
  obtain ⟨_, _, hc⟩ := TameOverZigzag.cofibration_colimMap (fun j ↦ tdeg deg j.left)
    (CostructuredArrow.proj (q (deg := deg) p) d ⋙ proj deg)
    (hdeg_comma (q (deg := deg) p) (tdeg deg) (fun f ↦ tdeg_cond hdeg f))
    (comma_tdeg_lt p d) h5 hComma
  rw [pointwiseLeftKanMap_app]
  have := hX d
  have := hY d
  have := cofibration_of_isIso ((q (deg := deg) p).leftKanExtensionObjIsoColimit X d).hom
  have := cofibration_of_isIso ((q (deg := deg) p).leftKanExtensionObjIsoColimit Y d).hom
  have := cofibrant_target ((q (deg := deg) p).leftKanExtensionObjIsoColimit Y d).hom
  have := cofibration_of_isIso ((q (deg := deg) p).leftKanExtensionObjIsoColimit Y d).inv
  infer_instance

/-- **Theorem 9.4.2(1)(c)** for `q`: the left Kan extension of a levelwise weak
equivalence of Reedy cofibrant diagrams is a pointwise weak equivalence. -/
theorem weakEquivalence_pointwiseLeftKanMap_q (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M) {X Y : Telescoped deg ⥤ M}
    [∀ t, HasColimit (latchingDiagram X t)] [∀ t, HasColimit (latchingDiagram Y t)]
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y) (f : X ⟶ Y)
    (hw : ∀ t, WeakEquivalence (f.app t)) :
    ∃ (_ : (q (deg := deg) p).HasPointwiseLeftKanExtension X)
      (_ : (q (deg := deg) p).HasPointwiseLeftKanExtension Y),
      ∀ d, WeakEquivalence ((pointwiseLeftKanMap (q (deg := deg) p) f).app d) := by
  obtain ⟨hKX, _⟩ := reedyCofibrant_leftKanExtension_q hdeg p h5 X hX
  obtain ⟨hKY, _⟩ := reedyCofibrant_leftKanExtension_q hdeg p h5 Y hY
  refine ⟨hKX, hKY, fun d ↦ ?_⟩
  obtain ⟨_, hX'⟩ := isReedyCofibrant_comma (q (deg := deg) p) (tdeg deg)
    (fun f ↦ tdeg_cond hdeg f) X (d₂ := d) hX
  obtain ⟨_, hY'⟩ := isReedyCofibrant_comma (q (deg := deg) p) (tdeg deg)
    (fun f ↦ tdeg_cond hdeg f) Y (d₂ := d) hY
  obtain ⟨_, _, hc⟩ := TameOverZigzag.weakEquivalence_colimMap (fun j ↦ tdeg deg j.left)
    (CostructuredArrow.proj (q (deg := deg) p) d ⋙ proj deg)
    (hdeg_comma (q (deg := deg) p) (tdeg deg) (fun f ↦ tdeg_cond hdeg f))
    (comma_tdeg_lt p d) h5 h5t hX' hY'
    (Functor.whiskerLeft (CostructuredArrow.proj (q (deg := deg) p) d) f) (fun j ↦ hw j.left)
  rw [pointwiseLeftKanMap_app]
  have := weakEquivalence_of_isIso ((q (deg := deg) p).leftKanExtensionObjIsoColimit X d).hom
  have := weakEquivalence_of_isIso ((q (deg := deg) p).leftKanExtensionObjIsoColimit Y d).inv
  infer_instance

end Relative

end Telescoped

end ABCCofibrations
