/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ZigzagTelescopicWE
public import ABCCofibrations.ReedyBoundedRelative
public import ABCCofibrations.ReedySmallFactorization
public import ABCCofibrations.DegreeColimits

/-! # Lemma K′ up to shift, on sequences of truncated colimits

Let `C` be a direct category with degree `deg`, and `(A, α, β)` a contraction of
`C` onto an object `e` of degree `0`, with `deg (A x) ≤ deg x + 1`. For a Reedy
cofibrant `Z : C ⥤ M`, let `seq Z` be the strict sequence
`n ↦ colim_{C^{≤ n}} Z`. Then (`seqTelWE_ι_of_weakContraction`), if `Z` inverts the
maps of Lemma K′, the inclusion of the constant sequence at `Z e` into `seq Z` is
a telescopic weak equivalence. The proof is Lemma K′ with every identity holding
up to one shift: the contraction maps `C^{≤ n}` into `C^{≤ n+1}`, giving maps
`seq W ⟶ seq Z [1]`, and the shift lemma absorbs the shift. Only CF5 and two out
of six are used; CF6 is not.

This is step 5 of the route to P4 in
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

/-- Reedy cofibrations are pointwise cofibrations for any direct category, using
CF5(1) only: each latching category has bounded degree. -/
theorem reedyCofibrationsArePointwise_of_deg (h5 : CoproductCofibrationAxiom.{w} M)
    {D : Type w} [SmallCategory D] (deg : D → ℕ)
    (hdeg : ∀ {a b : D} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h) :
    ReedyCofibrationsArePointwise D M := by
  intro X Y _ _ f hf d
  have hL := cofibration_latchingObjMap_of_bounded h5 deg hdeg hf d
  refine ⟨hL, ?_⟩
  obtain ⟨hLX, hiX⟩ := hf.1 d
  obtain ⟨hLY, -⟩ := hf.2.1 d
  obtain ⟨P, l, r, c, hP, hl, hr, hc⟩ := hf.2.2 d
  have : IsCofibrant (X.obj d) := cofibrant_target (latchingMap X d)
  have : Cofibration l := cofibration_of_isPushout hP.flip
  rw [← hl]
  infer_instance

namespace ContractionSeq

variable {C : Type} [SmallCategory C] (deg : C → ℕ)

section Seq

variable (Z : C ⥤ M) [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ Z)]

/-- The sequence `n ↦ colim_{C^{≤ n}} Z`. -/
noncomputable def seq : ℕ ⥤ M := Zigzag.succFunctor ⋙ degreeColimits deg Z

/-- The inclusion of `Z x` into `colim_{C^{≤ n}} Z`. -/
noncomputable def seqι (x : C) (n : ℕ) (h : deg x ≤ n) : Z.obj x ⟶ (seq deg Z).obj n :=
  colimit.ι ((degreeBelow deg (n + 1)).ι ⋙ Z) ⟨x, Nat.lt_succ_of_le h⟩

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
@[reassoc]
theorem seqι_map (x : C) {n m : ℕ} (h : deg x ≤ n) (hnm : n ≤ m) :
    seqι deg Z x n h ≫ (seq deg Z).map (homOfLE hnm) = seqι deg Z x m (h.trans hnm) :=
  ι_degreeColimitMap deg _ _ _

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
@[reassoc]
theorem seqι_w {x y : C} (g : x ⟶ y) (n : ℕ) (hx : deg x ≤ n) (hy : deg y ≤ n) :
    Z.map g ≫ seqι deg Z y n hy = seqι deg Z x n hx :=
  colimit.w ((degreeBelow deg (n + 1)).ι ⋙ Z)
    (ObjectProperty.homMk g :
      (⟨x, Nat.lt_succ_of_le hx⟩ : (degreeBelow deg (n + 1)).FullSubcategory) ⟶
        ⟨y, Nat.lt_succ_of_le hy⟩)

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
theorem seq_hom_ext {T : M} {n : ℕ} {u v : (seq deg Z).obj n ⟶ T}
    (h : ∀ x (hx : deg x ≤ n), seqι deg Z x n hx ≫ u = seqι deg Z x n hx ≫ v) : u = v :=
  colimit.hom_ext (fun σ ↦ h σ.obj (Nat.le_of_lt_succ σ.property))

/-- The inclusion of the constant sequence at an object of degree `0`. -/
noncomputable def constι (x : C) (hx : deg x = 0) :
    (Functor.const ℕ).obj (Z.obj x) ⟶ seq deg Z where
  app n := seqι deg Z x n (by omega)
  naturality n m g := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    rw [show g = homOfLE (leOfHom g) from rfl, seqι_map]

/-- The inclusion of the constant sequence at an object of degree `≤ 1`, from level `1`. -/
noncomputable def constι₁ (x : C) (hx : deg x ≤ 1) :
    (Functor.const ℕ).obj (Z.obj x) ⟶ Zigzag.succFunctor ⋙ seq deg Z where
  app n := seqι deg Z x (n + 1) (by omega)
  naturality n m g := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Functor.comp_map]
    exact (seqι_map deg Z x _ _).symm

end Seq

section Maps

variable {Z Z' : C ⥤ M} [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ Z)]
  [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ Z')]

/-- The map of sequences induced by a map of diagrams. -/
noncomputable def seqMap (f : Z ⟶ Z') : seq deg Z ⟶ seq deg Z' :=
  Functor.whiskerLeft Zigzag.succFunctor (degreeColimitsMap deg f)

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
@[reassoc]
theorem seqι_seqMap (f : Z ⟶ Z') (x : C) (n : ℕ) (h : deg x ≤ n) :
    seqι deg Z x n h ≫ (seqMap deg f).app n = f.app x ≫ seqι deg Z' x n h :=
  ι_colimMap (Functor.whiskerLeft (degreeBelow deg (n + 1)).ι f) ⟨x, Nat.lt_succ_of_le h⟩

variable {A : C ⥤ C} (hA : ∀ x, deg (A.obj x) ≤ deg x + 1)

include hA in
theorem deg_A_le {n : ℕ} (σ : (degreeBelow deg (n + 1)).FullSubcategory) :
    deg (A.obj σ.obj) ≤ n + 1 := by
  have h₁ := hA σ.obj
  have h₂ : deg σ.obj < n + 1 := σ.property
  omega

include hA in
/-- The components of the shifted map. -/
noncomputable def shiftSeqMapApp (w : Z ⟶ A ⋙ Z') (n : ℕ) :
    (seq deg Z).obj n ⟶ (seq deg Z').obj (n + 1) :=
  colimit.desc ((degreeBelow deg (n + 1)).ι ⋙ Z)
    ⟨(seq deg Z').obj (n + 1),
      { app σ := w.app σ.obj ≫ seqι deg Z' (A.obj σ.obj) (n + 1) (deg_A_le deg hA σ)
        naturality σ τ g := by
          simp only [Functor.comp_obj, ObjectProperty.ι_obj, Functor.const_obj_obj,
            Functor.comp_map, ObjectProperty.ι_map, Functor.const_obj_map, Category.comp_id]
          rw [← Category.assoc, w.naturality, Category.assoc]
          exact congrArg (w.app σ.obj ≫ ·) (seqι_w deg Z' (A.map g.hom) _ _ _) }⟩

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
@[reassoc]
theorem seqι_shiftSeqMapApp (w : Z ⟶ A ⋙ Z') (x : C) (n : ℕ) (h : deg x ≤ n) :
    seqι deg Z x n h ≫ shiftSeqMapApp deg hA w n =
      w.app x ≫ seqι deg Z' (A.obj x) (n + 1) (by have := hA x; omega) :=
  colimit.ι_desc _ _

include hA in
/-- The shifted map `seq W ⟶ seq Z [1]` induced by `w : W ⟶ A ⋙ Z`. -/
noncomputable def shiftSeqMap (w : Z ⟶ A ⋙ Z') :
    seq deg Z ⟶ Zigzag.succFunctor ⋙ seq deg Z' where
  app n := shiftSeqMapApp deg hA w n
  naturality n m g := by
    apply seq_hom_ext deg Z
    intro x hx
    have hnm := leOfHom g
    rw [show g = homOfLE hnm from rfl, seqι_map_assoc, seqι_shiftSeqMapApp,
      seqι_shiftSeqMapApp_assoc]
    exact congrArg (w.app x ≫ ·) (seqι_map deg Z' _ _ (Nat.succ_le_succ hnm)).symm

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
@[reassoc]
theorem seqι_shiftSeqMap (w : Z ⟶ A ⋙ Z') (x : C) (n : ℕ) (h : deg x ≤ n) :
    seqι deg Z x n h ≫ (shiftSeqMap deg hA w).app n =
      w.app x ≫ seqι deg Z' (A.obj x) (n + 1) (by have := hA x; omega) :=
  seqι_shiftSeqMapApp deg hA w x n h

/-- The components of the map from the sequence to a constant. -/
noncomputable def seqToConstApp {B : M} (q : Z ⟶ (Functor.const C).obj B) (n : ℕ) :
    (seq deg Z).obj n ⟶ B :=
  colimit.desc ((degreeBelow deg (n + 1)).ι ⋙ Z)
    ⟨B, { app σ := q.app σ.obj
          naturality σ τ g := by simp [q.naturality g.hom] }⟩

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
@[reassoc]
theorem seqι_seqToConstApp {B : M} (q : Z ⟶ (Functor.const C).obj B) (x : C) (n : ℕ)
    (h : deg x ≤ n) : seqι deg Z x n h ≫ seqToConstApp deg q n = q.app x :=
  colimit.ι_desc _ _

/-- The map from the sequence to a constant, induced by a map to a constant diagram. -/
noncomputable def seqToConst {B : M} (q : Z ⟶ (Functor.const C).obj B) :
    seq deg Z ⟶ (Functor.const ℕ).obj B where
  app n := seqToConstApp deg q n
  naturality n m g := by
    apply seq_hom_ext deg Z
    intro x hx
    rw [show g = homOfLE (leOfHom g) from rfl, seqι_map_assoc, seqι_seqToConstApp]
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
    exact (seqι_seqToConstApp deg q x n hx).symm

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
@[reassoc]
theorem seqι_seqToConst {B : M} (q : Z ⟶ (Functor.const C).obj B) (x : C) (n : ℕ)
    (h : deg x ≤ n) : seqι deg Z x n h ≫ (seqToConst deg q).app n = q.app x :=
  seqι_seqToConstApp deg q x n h

end Maps

section Telescopes

/-- Telescopic weak equivalences of sequences. -/
abbrev SeqTelWE {Y Y' : ℕ ⥤ M} (f : Y ⟶ Y') : Prop :=
  Zigzag.TelWE (Functor.whiskerLeft Zigzag.proj f)

variable (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)
include h5 h5t

theorem SeqTelWE.comp {Y₀ Y₁ Y₂ : ℕ ⥤ M} {f : Y₀ ⟶ Y₁} {g : Y₁ ⟶ Y₂} (hf : SeqTelWE f)
    (hg : SeqTelWE g) : SeqTelWE (f ≫ g) :=
  Zigzag.TelWE.comp h5 h5t hf hg

theorem SeqTelWE.of_comp_left {Y₀ Y₁ Y₂ : ℕ ⥤ M} {f : Y₀ ⟶ Y₁} {g : Y₁ ⟶ Y₂}
    (hf : SeqTelWE f) (hfg : SeqTelWE (f ≫ g)) : SeqTelWE g :=
  Zigzag.TelWE.of_comp_left h5 h5t hf hfg

theorem SeqTelWE.of_comp_right {Y₀ Y₁ Y₂ : ℕ ⥤ M} {f : Y₀ ⟶ Y₁} {g : Y₁ ⟶ Y₂}
    (hg : SeqTelWE g) (hfg : SeqTelWE (f ≫ g)) : SeqTelWE f :=
  Zigzag.TelWE.of_comp_right h5 h5t hg hfg

theorem seqTelWE_of_levelwise {Y Y' : ℕ ⥤ M} (f : Y ⟶ Y') (hf : ∀ n, WeakEquivalence (f.app n)) :
    SeqTelWE f :=
  Zigzag.telWE_of_levelwise h5 h5t _ (fun _ ↦ hf _)

theorem seqTelWE_shift (Y : ℕ ⥤ M) [∀ n, IsCofibrant (Y.obj n)] :
    SeqTelWE (Zigzag.shiftNat Y) :=
  Zigzag.telWE_shift h5 h5t Y

/-- A map is a telescopic weak equivalence iff its shift is. -/
theorem seqTelWE_shift_iff {Y Y' : ℕ ⥤ M} [∀ n, IsCofibrant (Y.obj n)]
    [∀ n, IsCofibrant (Y'.obj n)] (f : Y ⟶ Y') :
    SeqTelWE f ↔ SeqTelWE (Functor.whiskerLeft Zigzag.succFunctor f) := by
  have hnat : f ≫ Zigzag.shiftNat Y' =
      Zigzag.shiftNat Y ≫ Functor.whiskerLeft Zigzag.succFunctor f := by
    ext n
    exact (f.naturality _).symm
  constructor
  · intro hf
    have := SeqTelWE.comp h5 h5t hf (seqTelWE_shift h5 h5t Y')
    rw [hnat] at this
    exact SeqTelWE.of_comp_left h5 h5t (seqTelWE_shift h5 h5t Y) this
  · intro hf
    have := SeqTelWE.comp h5 h5t (seqTelWE_shift h5 h5t Y) hf
    rw [← hnat] at this
    exact SeqTelWE.of_comp_right h5 h5t (seqTelWE_shift h5 h5t Y') this

end Telescopes

section Contraction

variable {deg}
variable (hdeg : ∀ {a b : C} (f : a ⟶ b), deg a < deg b ∨ ∃ h : a = b, f = eqToHom h)

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
include hdeg in
theorem deg_mono' {a b : C} (f : a ⟶ b) : deg a ≤ deg b := by
  rcases hdeg f with h | ⟨h, _⟩
  · exact h.le
  · exact (congrArg deg h).le

variable (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)
include hdeg h5

omit h5 in
include h5 in
/-- Truncated colimits of Reedy cofibrant diagrams exist and are cofibrant. -/
theorem truncation_colimit (Z : C ⥤ M) [∀ x, HasColimit (latchingDiagram Z x)]
    (hZ : IsReedyCofibrant Z) (n : ℕ) :
    ∃ _ : HasColimit ((degreeBelow deg n).ι ⋙ Z),
      IsCofibrant (colimit ((degreeBelow deg n).ι ⋙ Z)) := by
  obtain ⟨_, hR⟩ := OpenDiagramSubcategory.isReedyCofibrant (degreeBelow deg n)
    (fun f hb ↦ lt_of_le_of_lt (deg_mono' hdeg f) hb) Z hZ
  exact reedyCofibrant_colimit_bounded h5 n _ (fun σ ↦ deg σ.obj)
    (fun f ↦ degreeCondition_fullSubcategory _ deg hdeg f) (fun σ ↦ σ.property) _ hR

include h5t

/-- A map of Reedy cofibrant diagrams that is a levelwise weak equivalence induces
a levelwise weak equivalence of truncated colimit sequences. -/
theorem weakEquivalence_seqMap {Z Z' : C ⥤ M} [∀ x, HasColimit (latchingDiagram Z x)]
    [∀ x, HasColimit (latchingDiagram Z' x)] (hZ : IsReedyCofibrant Z) (hZ' : IsReedyCofibrant Z')
    [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ Z)] [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ Z')]
    (f : Z ⟶ Z') (hf : ∀ x, WeakEquivalence (f.app x)) (n : ℕ) :
    WeakEquivalence ((seqMap deg f).app n) := by
  have hopen : IsOpenDiagramSubcategory (degreeBelow deg (n + 1)) :=
    fun g hb ↦ lt_of_le_of_lt (deg_mono' hdeg g) hb
  obtain ⟨_, hR⟩ := OpenDiagramSubcategory.isReedyCofibrant _ hopen Z hZ
  obtain ⟨_, hR'⟩ := OpenDiagramSubcategory.isReedyCofibrant _ hopen Z' hZ'
  obtain ⟨_, _, h⟩ := reedyCofibrant_colimMap_weakEquivalence_bounded h5 h5t (n + 1)
    (degreeBelow deg (n + 1)).FullSubcategory (fun σ ↦ deg σ.obj)
    (fun g ↦ degreeCondition_fullSubcategory _ deg hdeg g) (fun σ ↦ σ.property) _ _
    (Functor.whiskerLeft (degreeBelow deg (n + 1)).ι f) hR hR' (fun σ ↦ hf σ.obj)
  exact h

omit h5t in
theorem seq_cofibrant (Z : C ⥤ M) [∀ x, HasColimit (latchingDiagram Z x)]
    (hZ : IsReedyCofibrant Z) [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ Z)] (n : ℕ) :
    IsCofibrant ((seq deg Z).obj n) :=
  (truncation_colimit hdeg h5 Z hZ (n + 1)).2

variable (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
  WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
include h26

/-- **Lemma K up to shift.** If a Reedy cofibrant `W` inverts the contraction, the
inclusion of the constant sequence at `W e` into `seq W` is a telescopic weak
equivalence. -/
theorem seqTelWE_ι_of_contraction {A : C ⥤ C} (hA : ∀ x, deg (A.obj x) ≤ deg x + 1) (e : C)
    (he : deg e = 0) (α : 𝟭 C ⟶ A) (β : (Functor.const C).obj e ⟶ A)
    (W : C ⥤ M) [∀ x, HasColimit (latchingDiagram W x)] (hW : IsReedyCofibrant W)
    (hα : ∀ x, WeakEquivalence (W.map (α.app x))) (hβ : ∀ x, WeakEquivalence (W.map (β.app x)))
    [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ W)] :
    SeqTelWE (constι deg W e he) := by
  have : IsDirect C := ⟨⟨deg, fun f ↦ hdeg f⟩⟩
  have hcof : ReedyCofibrationsArePointwise C M := reedyCofibrationsArePointwise_of_deg h5 deg hdeg
  -- A replacement `q : Q ⟶ const (W e)`.
  obtain ⟨Q, _, iQ, q, hiQ, hq, -⟩ := reedy_factorization_small h5
    (ReedyDiagram.isReedyCofibrant_initial (D := C) (M := M))
    (initial.to (((Functor.const C).obj (W.obj e) : C ⥤ M) : ReedyDiagram C M))
  have hQ := hiQ.2.1
  -- Factor `[Wα, Wβ ∘ q] : W ⊔ Q ⟶ A ⋙ W`.
  let ιW : (⊥_ (ReedyDiagram C M) : C ⥤ M) ⟶ W := initial.to (W : ReedyDiagram C M)
  let ιQ : (⊥_ (ReedyDiagram C M) : C ⥤ M) ⟶ Q := initial.to (Q : ReedyDiagram C M)
  obtain ⟨_, _, hιW⟩ := (ReedyDiagram.cofibration_iff _).1
    (ReedyDiagram.isCofibrant_of_isReedyCofibrant (X := (W : ReedyDiagram C M)) hW)
  have : HasPushout ιW ιQ := hasPushout_of_pointwise ιW ιQ (hasPushout_app_of hcof ιQ hιW hQ)
  obtain ⟨_, hinr⟩ := IsReedyCofibration.isPushout_of (B := W) (C := Q) hcof
    (IsPushout.of_hasPushout ιW ιQ) hιW hQ
  let φα : W ⟶ A ⋙ W := Functor.whiskerRight α W
  let φβ : Q ⟶ A ⋙ W := q ≫ (Functor.constComp C e W).inv ≫ Functor.whiskerRight β W
  have hcond : ιW ≫ φα = ιQ ≫ φβ := by ext
  obtain ⟨U, _, iU, wU, hiU, hwU, hfac⟩ := reedy_factorization_small h5 hinr.2.1
    (pushout.desc φα φβ hcond)
  have hU := hiU.2.1
  let a : W ⟶ U := pushout.inl ιW ιQ ≫ iU
  let b : Q ⟶ U := pushout.inr ιW ιQ ≫ iU
  have haw (x : C) : a.app x ≫ wU.app x = W.map (α.app x) := by
    rw [← NatTrans.comp_app, Category.assoc, hfac, pushout.inl_desc]
    rfl
  have hbw (x : C) : b.app x ≫ wU.app x = q.app x ≫ W.map (β.app x) := by
    rw [← NatTrans.comp_app, Category.assoc, hfac, pushout.inr_desc]
    simp [φβ]
  have ha (x : C) : WeakEquivalence (a.app x) := by
    have := hwU x
    have := hα x
    exact weakEquivalence_of_postcomp_of_fac (haw x)
  have hb (x : C) : WeakEquivalence (b.app x) := by
    have := hwU x
    have := hβ x
    have := hq x
    have : WeakEquivalence (q.app x ≫ W.map (β.app x)) := inferInstance
    exact weakEquivalence_of_postcomp_of_fac (hbw x)
  -- Truncated colimits.
  have (n : ℕ) : HasColimit ((degreeBelow deg n).ι ⋙ Q) := (truncation_colimit hdeg h5 Q hQ n).1
  have (n : ℕ) : HasColimit ((degreeBelow deg n).ι ⋙ U) := (truncation_colimit hdeg h5 U hU n).1
  have := seq_cofibrant hdeg h5 W hW
  have := seq_cofibrant hdeg h5 Q hQ
  have := seq_cofibrant hdeg h5 U hU
  have hWe : IsCofibrant (W.obj e) := hW.isCofibrant_obj e
  have hQe : IsCofibrant (Q.obj e) := hQ.isCofibrant_obj e
  -- The maps of sequences.
  have ha' := seqTelWE_of_levelwise h5 h5t (seqMap deg a)
    (weakEquivalence_seqMap hdeg h5 h5t hW hU a ha)
  have hb' := seqTelWE_of_levelwise h5 h5t (seqMap deg b)
    (weakEquivalence_seqMap hdeg h5 h5t hQ hU b hb)
  let ρ := shiftSeqMap deg hA wU
  have h1 : seqMap deg a ≫ ρ = Zigzag.shiftNat (seq deg W) := by
    ext n
    apply seq_hom_ext deg W
    intro x hx
    rw [NatTrans.comp_app, seqι_seqMap_assoc, seqι_shiftSeqMap, ← Category.assoc, haw,
      seqι_w deg W (α.app x) (n + 1) (show deg x ≤ n + 1 by omega)
        (by have := hA x; omega)]
    exact (seqι_map deg W x hx (Nat.le_succ n)).symm
  have hρ : SeqTelWE ρ := SeqTelWE.of_comp_left h5 h5t ha'
    (by rw [h1]; exact seqTelWE_shift h5 h5t _)
  have he1 : deg e ≤ 1 := by omega
  have h2 : seqMap deg b ≫ ρ = seqToConst deg q ≫ constι₁ deg W e he1 := by
    ext n
    apply seq_hom_ext deg Q
    intro x hx
    rw [NatTrans.comp_app, seqι_seqMap_assoc, seqι_shiftSeqMap, ← Category.assoc, hbw,
      NatTrans.comp_app, seqι_seqToConst_assoc, Category.assoc,
      seqι_w deg W (β.app x) (n + 1) (show deg e ≤ n + 1 by omega)
        (by have := hA x; omega)]
    rfl
  have hκι : SeqTelWE (seqToConst deg q ≫ constι₁ deg W e he1) := by
    rw [← h2]
    exact SeqTelWE.comp h5 h5t hb' hρ
  have h3 : constι deg Q e he ≫ seqToConst deg q = (Functor.const ℕ).map (q.app e) := by
    ext n
    exact seqι_seqToConst deg q e n (by omega)
  have hincκ : SeqTelWE (constι deg Q e he ≫ seqToConst deg q) := by
    rw [h3]
    exact seqTelWE_of_levelwise h5 h5t _ (fun _ ↦ hq e)
  have hι₁ : SeqTelWE (constι₁ deg W e he1) := by
    refine Zigzag.TelWE.of_twoOutOfSix h5 h5t h26 (f := Functor.whiskerLeft Zigzag.proj
      (constι deg Q e he)) (g := Functor.whiskerLeft Zigzag.proj (seqToConst deg q)) ?_ ?_
    · rw [← Functor.whiskerLeft_comp]
      exact hincκ
    · rw [← Functor.whiskerLeft_comp]
      exact hκι
  have h4 : constι deg W e he ≫ Zigzag.shiftNat (seq deg W) = constι₁ deg W e he1 := by
    ext n
    exact seqι_map deg W e (show deg e ≤ n by omega) (Nat.le_succ n)
  rw [← h4] at hι₁
  exact SeqTelWE.of_comp_right h5 h5t (seqTelWE_shift h5 h5t _) hι₁

/-- **Lemma K′ up to shift.** If a Reedy cofibrant `Z` inverts the maps `A α_x`,
`A β_x`, `α_e` and `α_{A e}`, the inclusion of the constant sequence at `Z e` into
`seq Z` is a telescopic weak equivalence. Only CF5 and two out of six are used. -/
theorem seqTelWE_ι_of_weakContraction {A : C ⥤ C} (hA : ∀ x, deg (A.obj x) ≤ deg x + 1)
    (e : C) (he : deg e = 0) (α : 𝟭 C ⟶ A) (β : (Functor.const C).obj e ⟶ A)
    (Z : C ⥤ M) [∀ x, HasColimit (latchingDiagram Z x)] (hZ : IsReedyCofibrant Z)
    (hAα : ∀ x, WeakEquivalence (Z.map (A.map (α.app x))))
    (hAβ : ∀ x, WeakEquivalence (Z.map (A.map (β.app x))))
    (hαe : WeakEquivalence (Z.map (α.app e))) (hαAe : WeakEquivalence (Z.map (α.app (A.obj e))))
    [∀ n, HasColimit ((degreeBelow deg n).ι ⋙ Z)] :
    SeqTelWE (constι deg Z e he) := by
  have : IsDirect C := ⟨⟨deg, fun f ↦ hdeg f⟩⟩
  obtain ⟨W, _, a, w, ha, hw, hfac⟩ := reedy_factorization_small h5 hZ (Functor.whiskerRight α Z)
  have hW := ha.2.1
  have haw (x : C) : a.app x ≫ w.app x = Z.map (α.app x) := by
    rw [← NatTrans.comp_app, hfac]
    rfl
  -- `W` inverts the contraction.
  have hWα (x : C) : WeakEquivalence (W.map (α.app x)) := by
    have := hw (A.obj x)
    have := hw x
    have := hAα x
    have : WeakEquivalence (W.map (α.app x) ≫ w.app (A.obj x)) := by
      rw [w.naturality]
      change WeakEquivalence (w.app x ≫ Z.map (A.map (α.app x)))
      infer_instance
    exact weakEquivalence_of_postcomp _ (w.app (A.obj x))
  have hWβ (x : C) : WeakEquivalence (W.map (β.app x)) := by
    have := hw (A.obj x)
    have := hw e
    have := hAβ x
    have : WeakEquivalence (W.map (β.app x) ≫ w.app (A.obj x)) := by
      rw [w.naturality]
      change WeakEquivalence (w.app e ≫ Z.map (A.map (β.app x)))
      infer_instance
    exact weakEquivalence_of_postcomp _ (w.app (A.obj x))
  have (n : ℕ) : HasColimit ((degreeBelow deg n).ι ⋙ W) := (truncation_colimit hdeg h5 W hW n).1
  have := seq_cofibrant hdeg h5 Z hZ
  have := seq_cofibrant hdeg h5 W hW
  have hK := seqTelWE_ι_of_contraction hdeg h5 h5t h26 hA e he α β W hW hWα hWβ
  -- The maps of sequences.
  let a' := seqMap deg a
  let ρ := shiftSeqMap deg hA w
  have h1 : a' ≫ ρ = Zigzag.shiftNat (seq deg Z) := by
    ext n
    apply seq_hom_ext deg Z
    intro x hx
    rw [NatTrans.comp_app, seqι_seqMap_assoc, seqι_shiftSeqMap, ← Category.assoc, haw,
      seqι_w deg Z (α.app x) (n + 1) (show deg x ≤ n + 1 by omega) (by have := hA x; omega)]
    exact (seqι_map deg Z x hx (Nat.le_succ n)).symm
  have hAe : deg (A.obj e) ≤ 1 := by have := hA e; omega
  have he1 : deg e ≤ 1 := by omega
  have h2 : constι deg W e he ≫ ρ ≫ Functor.whiskerLeft Zigzag.succFunctor a' =
      (Functor.const ℕ).map (w.app e ≫ a.app (A.obj e)) ≫ constι₁ deg W (A.obj e) hAe := by
    ext n
    change seqι deg W e n (by omega) ≫ (shiftSeqMap deg hA w).app n ≫
      (seqMap deg a).app (n + 1) = _
    rw [seqι_shiftSeqMap_assoc, seqι_seqMap]
    simp only [Functor.const_map_app, NatTrans.comp_app, Category.assoc]
    rfl
  have h3 : constι₁ deg W e he1 =
      (Functor.const ℕ).map (W.map (β.app e)) ≫ constι₁ deg W (A.obj e) hAe := by
    ext n
    exact (seqι_w deg W (β.app e) (n + 1) (show deg e ≤ n + 1 by omega) (by omega)).symm
  have h4 : constι deg W e he ≫ Zigzag.shiftNat (seq deg W) = constι₁ deg W e he1 := by
    ext n
    exact seqι_map deg W e (show deg e ≤ n by omega) (Nat.le_succ n)
  have hι₁e : SeqTelWE (constι₁ deg W e he1) := by
    rw [← h4]
    exact SeqTelWE.comp h5 h5t hK (seqTelWE_shift h5 h5t _)
  have hι₁Ae : SeqTelWE (constι₁ deg W (A.obj e) hAe) := by
    rw [h3] at hι₁e
    exact SeqTelWE.of_comp_left h5 h5t
      (seqTelWE_of_levelwise h5 h5t _ (fun _ ↦ hWβ e)) hι₁e
  have hae : WeakEquivalence (a.app e) := by
    have := hw e
    exact weakEquivalence_of_postcomp_of_fac (haw e)
  have haAe : WeakEquivalence (a.app (A.obj e)) := by
    have := hw (A.obj e)
    exact weakEquivalence_of_postcomp_of_fac (haw (A.obj e))
  have hwa : SeqTelWE (constι deg W e he ≫ ρ ≫ Functor.whiskerLeft Zigzag.succFunctor a') := by
    rw [h2]
    refine SeqTelWE.comp h5 h5t (seqTelWE_of_levelwise h5 h5t _ (fun _ ↦ ?_)) hι₁Ae
    have := hw e
    change WeakEquivalence (w.app e ≫ a.app (A.obj e))
    infer_instance
  have hρa : SeqTelWE (ρ ≫ Functor.whiskerLeft Zigzag.succFunctor a') :=
    SeqTelWE.of_comp_left h5 h5t hK hwa
  -- Two out of six for `a', ρ, a'[1]`.
  have ha1 : SeqTelWE (Functor.whiskerLeft Zigzag.succFunctor a') := by
    refine Zigzag.TelWE.of_twoOutOfSix h5 h5t h26 (f := Functor.whiskerLeft Zigzag.proj a')
      (g := Functor.whiskerLeft Zigzag.proj ρ) ?_ ?_
    · rw [← Functor.whiskerLeft_comp, h1]
      exact seqTelWE_shift h5 h5t _
    · rw [← Functor.whiskerLeft_comp]
      exact hρa
  have ha' : SeqTelWE a' := (seqTelWE_shift_iff h5 h5t a').2 ha1
  have h5' : constι deg Z e he ≫ a' = (Functor.const ℕ).map (a.app e) ≫ constι deg W e he := by
    ext n
    exact seqι_seqMap deg a e n (by omega)
  have : SeqTelWE (constι deg Z e he ≫ a') := by
    rw [h5']
    exact SeqTelWE.comp h5 h5t (seqTelWE_of_levelwise h5 h5t _ (fun _ ↦ hae)) hK
  exact SeqTelWE.of_comp_right h5 h5t ha' this

end Contraction

end ContractionSeq

end ABCCofibrations
