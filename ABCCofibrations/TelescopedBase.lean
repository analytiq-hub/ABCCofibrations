/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedTerminal

/-! # The base diagram of a restricted telescope diagram

Let `X` be a restricted Reedy cofibrant diagram on the telescope `T(E)` of a
direct category `E`, and let `pr : T(E) ⥤ E` forget the zigzag coordinate. The
base diagram `X̄ = Lan_pr X` is Reedy cofibrant (`reedyCofibrant_base`), and,
assuming T3c, the unit `X ⟶ pr^* X̄` is a levelwise weak equivalence
(`weakEquivalence_baseUnit`).

The comma category `(pr ↓ x)` is isomorphic to the telescope of `E/x`, which has
the terminal object `𝟙 x`, so `weakEquivalence_colimit_ι_of_terminal` applies.
CF6 is not used.

This is step 3 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Telescoped

variable {E : Type} [SmallCategory E] {deg : E → ℕ}

section Comma

variable (x : E)

/-- The degree on `E/x`. -/
def overDeg (y : Over x) : ℕ := deg y.left

/-- The comparison `T(E/x) ⥤ (pr ↓ x)`. -/
def commaComparison :
    Telescoped (overDeg (deg := deg) x) ⥤ CostructuredArrow (toBase deg) x where
  obj t := CostructuredArrow.mk (Y := (⟨(t.obj.1.left, t.obj.2), t.property⟩ : Telescoped deg))
    t.obj.1.hom
  map f := CostructuredArrow.homMk (mkHom f.hom.1.left (leOfHom f.hom.2)) (Over.w f.hom.1)
  map_id _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' rfl
  map_comp _ _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' rfl

instance : (commaComparison (deg := deg) x).Faithful where
  map_injective {_ _} f g h := by
    apply ObjectProperty.hom_ext
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    apply Over.OverMorphism.ext
    exact congrArg (fun k ↦ k.left.hom.1) h

instance : (commaComparison (deg := deg) x).Full where
  map_surjective {s t} g :=
    ⟨ObjectProperty.homMk (Over.homMk g.left.hom.1 (CostructuredArrow.w g), g.left.hom.2), by
      apply CostructuredArrow.hom_ext
      exact hom_ext' rfl⟩

theorem commaComparison_injective (s t : Telescoped (overDeg (deg := deg) x))
    (h : (commaComparison x).obj s = (commaComparison x).obj t) : s = t := by
  obtain ⟨⟨⟨sl, ⟨⟨⟩⟩, sh⟩, sz⟩, hs⟩ := s
  obtain ⟨⟨⟨tl, ⟨⟨⟩⟩, th⟩, tz⟩, ht⟩ := t
  have h₁ := congrArg (fun k ↦ k.left.obj) h
  simp only [commaComparison, CostructuredArrow.mk_left, Prod.mk.injEq] at h₁
  obtain ⟨rfl, rfl⟩ := h₁
  simp only [commaComparison, CostructuredArrow.mk] at h
  cases h
  rfl

theorem commaComparison_surjective (k : CostructuredArrow (toBase deg) x) :
    ∃ t, (commaComparison (deg := deg) x).obj t = k := by
  obtain ⟨⟨⟨l, z⟩, hl⟩, ⟨⟨⟩⟩, f⟩ := k
  exact ⟨⟨(Over.mk f, z), hl⟩, rfl⟩

instance : (commaComparison (deg := deg) x).EssSurj where
  mem_essImage k := by
    obtain ⟨t, rfl⟩ := commaComparison_surjective x k
    exact ⟨t, ⟨Iso.refl _⟩⟩

instance : (commaComparison (deg := deg) x).Final := by
  have : (commaComparison (deg := deg) x).IsEquivalence := { }
  exact Functor.final_of_isRightAdjoint _

end Comma

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

variable (hdeg : ∀ {x y : E} (f : x ⟶ y), deg x < deg y ∨ ∃ h : x = y, f = eqToHom h)
include hdeg

/-- The comma categories of `pr : T(E) ⥤ E` have bounded degree. -/
theorem tdeg_base_comma_lt (x : E) (j : CostructuredArrow (toBase deg) x) :
    tdeg deg j.left < deg x + 2 := by
  have h₁ : deg j.left.obj.1 ≤ deg x := by
    rcases hdeg j.hom with h | ⟨h, _⟩
    · exact h.le
    · exact (congrArg deg h).le
  have h₂ := Zigzag.deg_lt_two j.left.obj.2
  unfold tdeg
  omega

/-- **The base diagram is Reedy cofibrant.** `Lan_pr X` of a Reedy cofibrant
`T(E)`-diagram is Reedy cofibrant on `E`. Only CF5(1) is used beyond CF1–CF4. -/
theorem reedyCofibrant_base (h5 : CoproductCofibrationAxiom.{0} M) (X : Telescoped deg ⥤ M)
    [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X) :
    ∃ (_ : (toBase deg).HasPointwiseLeftKanExtension X)
      (_ : ∀ x, HasColimit (latchingDiagram ((toBase deg).leftKanExtension X) x)),
      IsReedyCofibrant ((toBase deg).leftKanExtension X) := by
  have : IsDirect E := ⟨⟨deg, fun f ↦ hdeg f⟩⟩
  exact reedyCofibrant_leftKanExtension_reedy_bounded (toBase deg) h5 (tdeg deg)
    (fun f ↦ tdeg_cond hdeg f) (fun x ↦ ⟨_, tdeg_base_comma_lt hdeg x⟩) X hX

/-- **The unit of the base diagram.** Assume T3c. For a restricted Reedy cofibrant
diagram on `T(E)`, the unit `X ⟶ pr^* Lan_pr X` is a levelwise weak equivalence.
Only CF5 and two out of six are used beyond CF1–CF4. -/
theorem weakEquivalence_baseUnit (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M)
    (X : Telescoped deg ⥤ M) [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X)
    (hZ : ∀ {s t : Telescoped deg} (f : s ⟶ t), s.obj.1 = t.obj.1 → WeakEquivalence (X.map f))
    [(toBase deg).HasPointwiseLeftKanExtension X] (t : Telescoped deg) :
    WeakEquivalence (((toBase deg).leftKanExtensionUnit X).app t) := by
  let x := t.obj.1
  let D := CostructuredArrow.proj (toBase deg) x ⋙ X
  let Φ := commaComparison (deg := deg) x
  -- The transported diagram on `T(E/x)`.
  have hdeg' : ∀ {a b : Over x} (f : a ⟶ b),
      overDeg (deg := deg) x a < overDeg x b ∨ ∃ h : a = b, f = eqToHom h :=
    fun f ↦ hdeg_comma (𝟭 E) deg hdeg f
  obtain ⟨_, hD⟩ := isReedyCofibrant_comma (toBase deg) (tdeg deg) (fun f ↦ tdeg_cond hdeg f) X
    (d₂ := x) hX
  obtain ⟨_, hX'⟩ := OpenEmbedding.isReedyCofibrant Φ (commaComparison_injective x)
    (fun t _ ↦ commaComparison_surjective x _) D hD
  have : HasColimit (Φ ⋙ D) := Functor.Final.comp_hasColimit Φ
  have hZ' : ∀ {s t : Telescoped (overDeg (deg := deg) x)} (f : s ⟶ t), s.obj.1 = t.obj.1 →
      WeakEquivalence ((Φ ⋙ D).map f) := by
    intro s t f h
    exact hZ _ (congrArg Comma.left h)
  -- The terminal object `𝟙 x` of `E/x`.
  let t' : Telescoped (overDeg (deg := deg) x) := ⟨(Over.mk (𝟙 x), t.obj.2), t.property⟩
  have hι' := weakEquivalence_colimit_ι_of_terminal h5 h5t h26 hT hdeg'
    (Over.mkIdTerminal : IsTerminal (Over.mk (𝟙 x)))
    (Φ ⋙ D) hX' hZ' t.obj.2 t.property
  have hpre : IsIso (colimit.pre D Φ) := Functor.Final.colimit_pre_isIso _
  have := weakEquivalence_of_isIso (colimit.pre D Φ)
  have hι : WeakEquivalence (colimit.ι D (Φ.obj t')) := by
    have : WeakEquivalence (colimit.ι (Φ ⋙ D) t' ≫ colimit.pre D Φ) := by
      change WeakEquivalence (colimit.ι (Φ ⋙ D) (withZ (Over.mk (𝟙 x)) t.obj.2 t.property) ≫
        colimit.pre D Φ)
      infer_instance
    rwa [colimit.ι_pre] at this
  have h := Functor.leftKanExtensionUnit_leftKanExtensionObjIsoColimit_hom (toBase deg) X t
  have : WeakEquivalence (((toBase deg).leftKanExtensionUnit X).app t ≫
      ((toBase deg).leftKanExtensionObjIsoColimit X ((toBase deg).obj t)).hom) := by
    rw [h]
    exact hι
  have := weakEquivalence_of_isIso
    ((toBase deg).leftKanExtensionObjIsoColimit X ((toBase deg).obj t)).hom
  exact weakEquivalence_of_postcomp _
    ((toBase deg).leftKanExtensionObjIsoColimit X ((toBase deg).obj t)).hom

end Telescoped

end ABCCofibrations
