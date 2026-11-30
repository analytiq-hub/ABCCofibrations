/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedKeyStep

/-! # The key step on comma categories of a telescope

Let `p : E ⥤ D` with `E` direct, `q = p ∘ pr : T(E) ⥤ D`, and `d : D`. The comma
category `(q ↓ d)` is isomorphic to the telescope `T((p ↓ d))`
(`qComparison`), with degrees taken from `E`.

Suppose `(p ↓ d)` has a contraction `(A, α, β)` onto an object `e` of degree `0`,
with `deg (A x) ≤ deg x + 1`, such that `e` and every `A x` have invertible
structure maps. Then for a Reedy cofibrant `T(E)`-diagram `X` inverting the arrows
over isomorphisms of `D`, `X (e, a 0) ⟶ colim_{(q ↓ d)} X` is a weak equivalence
(`weakEquivalence_colimit_ι_comma`), assuming T3c and two out of six. CF6 is not
used.

The maps `A α_x`, `A β_x`, `α_e` and `α_{A e}` lie over isomorphisms of `D`, so the
base of the transported diagram inverts them, and the key step on `T((p ↓ d))`
applies.

This is step 6 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6), for a general `p`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Telescoped

variable {E : Type} [SmallCategory E] {deg : E → ℕ} {D : Type} [SmallCategory D]
  (p : E ⥤ D) (d : D)

section Comparison

/-- The degree on `(p ↓ d)`. -/
def commaDeg (y : CostructuredArrow p d) : ℕ := deg y.left

/-- The comparison `T((p ↓ d)) ⥤ (q ↓ d)`. -/
def qComparison :
    Telescoped (commaDeg (deg := deg) p d) ⥤ CostructuredArrow (q (deg := deg) p) d where
  obj t := CostructuredArrow.mk (Y := (⟨(t.obj.1.left, t.obj.2), t.property⟩ : Telescoped deg))
    t.obj.1.hom
  map f := CostructuredArrow.homMk (mkHom f.hom.1.left (leOfHom f.hom.2))
    (CostructuredArrow.w f.hom.1)
  map_id _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' rfl
  map_comp _ _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' rfl

instance : (qComparison (deg := deg) p d).Faithful where
  map_injective {_ _} f g h := by
    apply ObjectProperty.hom_ext
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    apply CostructuredArrow.hom_ext
    exact congrArg (fun k ↦ k.left.hom.1) h

instance : (qComparison (deg := deg) p d).Full where
  map_surjective {s t} g :=
    ⟨ObjectProperty.homMk (CostructuredArrow.homMk g.left.hom.1 (CostructuredArrow.w g),
      g.left.hom.2), by
      apply CostructuredArrow.hom_ext
      exact hom_ext' rfl⟩

theorem qComparison_injective (s t : Telescoped (commaDeg (deg := deg) p d))
    (h : (qComparison p d).obj s = (qComparison p d).obj t) : s = t := by
  obtain ⟨⟨⟨sl, ⟨⟨⟩⟩, sh⟩, sz⟩, hs⟩ := s
  obtain ⟨⟨⟨tl, ⟨⟨⟩⟩, th⟩, tz⟩, ht⟩ := t
  have h₁ := congrArg (fun k ↦ k.left.obj) h
  simp only [qComparison, CostructuredArrow.mk_left, Prod.mk.injEq] at h₁
  obtain ⟨rfl, rfl⟩ := h₁
  simp only [qComparison, CostructuredArrow.mk] at h
  cases h
  rfl

theorem qComparison_surjective (k : CostructuredArrow (q (deg := deg) p) d) :
    ∃ t, (qComparison (deg := deg) p d).obj t = k := by
  obtain ⟨⟨⟨l, z⟩, hl⟩, ⟨⟨⟩⟩, f⟩ := k
  exact ⟨⟨(CostructuredArrow.mk f, z), hl⟩, rfl⟩

instance : (qComparison (deg := deg) p d).EssSurj where
  mem_essImage k := by
    obtain ⟨t, rfl⟩ := qComparison_surjective p d k
    exact ⟨t, ⟨Iso.refl _⟩⟩

instance : (qComparison (deg := deg) p d).Final := by
  have : (qComparison (deg := deg) p d).IsEquivalence := { }
  exact Functor.final_of_isRightAdjoint _

end Comparison

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- A map of `(p ↓ d)` between objects with invertible structure maps lies over an
isomorphism of `D`. -/
theorem isIso_map_left_of_isIso_hom {x y : CostructuredArrow p d} (g : x ⟶ y) [IsIso x.hom]
    [IsIso y.hom] : IsIso (p.map g.left) := by
  have h : p.map g.left = x.hom ≫ inv y.hom := by
    rw [← CostructuredArrow.w g]
    simp
  rw [h]
  infer_instance

/-- **The key step on `(q ↓ d)`.** Let `(p ↓ d)` have a contraction `(A, α, β)` onto
an object `e` of degree `0`, with `deg (A x) ≤ deg x + 1`, such that `e` and every
`A x` have invertible structure maps. Assume T3c and two out of six. For a Reedy
cofibrant `T(E)`-diagram `X` inverting the arrows over isomorphisms of `D`,
`X (e, a 0) ⟶ colim_{(q ↓ d)} X` is a weak equivalence. Only CF5 is used beyond
CF1–CF4. -/
theorem weakEquivalence_colimit_ι_comma (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M)
    (hdeg : ∀ {x y : E} (f : x ⟶ y), deg x < deg y ∨ ∃ h : x = y, f = eqToHom h)
    {A : CostructuredArrow p d ⥤ CostructuredArrow p d}
    (hA : ∀ x, deg (A.obj x).left ≤ deg x.left + 1) (e : CostructuredArrow p d)
    (he : deg e.left = 0) (α : 𝟭 _ ⟶ A) (β : (Functor.const _).obj e ⟶ A)
    [IsIso e.hom] [∀ x, IsIso (A.obj x).hom]
    (X : Telescoped deg ⥤ M) [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X)
    (hq : ∀ {s t : Telescoped deg} (f : s ⟶ t), IsIso ((q p).map f) → WeakEquivalence (X.map f))
    [HasColimit (CostructuredArrow.proj (q (deg := deg) p) d ⋙ X)] :
    WeakEquivalence (colimit.ι (CostructuredArrow.proj (q (deg := deg) p) d ⋙ X)
      (CostructuredArrow.mk (Y := withZ e.left (Zigzag.a 0) (by rw [he]; exact Nat.zero_le _))
        e.hom)) := by
  let Φ := qComparison (deg := deg) p d
  let X' := CostructuredArrow.proj (q (deg := deg) p) d ⋙ X
  have hdegC : ∀ {x y : CostructuredArrow p d} (f : x ⟶ y),
      commaDeg (deg := deg) p d x < commaDeg p d y ∨ ∃ h : x = y, f = eqToHom h :=
    fun f ↦ hdeg_comma p deg hdeg f
  -- The transported diagram on `T((p ↓ d))`.
  obtain ⟨_, hX'⟩ := isReedyCofibrant_comma (q (deg := deg) p) (tdeg deg)
    (fun f ↦ tdeg_cond hdeg f) X (d₂ := d) hX
  obtain ⟨_, hY⟩ := OpenEmbedding.isReedyCofibrant Φ (qComparison_injective p d)
    (fun t _ ↦ qComparison_surjective p d _) X' hX'
  let Y := Φ ⋙ X'
  have : HasColimit Y := Functor.Final.comp_hasColimit Φ
  have hYq {s t : Telescoped (commaDeg (deg := deg) p d)} (f : s ⟶ t)
      (h : IsIso (p.map f.hom.1.left)) : WeakEquivalence (Y.map f) :=
    hq _ h
  have hZ {s t : Telescoped (commaDeg (deg := deg) p d)} (f : s ⟶ t) (h : s.obj.1 = t.obj.1) :
      WeakEquivalence (Y.map f) := by
    apply hYq
    rcases hdegC f.hom.1 with h' | ⟨h', hf⟩
    · exact absurd h' (by rw [h]; exact lt_irrefl _)
    · rw [hf]
      infer_instance
  -- The base inverts the maps over isomorphisms of `D`.
  obtain ⟨_, _, hYb⟩ := reedyCofibrant_base hdegC h5 Y hY
  let Yb := (toBase (commaDeg (deg := deg) p d)).leftKanExtension Y
  have hb {x y : CostructuredArrow p d} (g : x ⟶ y) (hg : IsIso (p.map g.left)) :
      WeakEquivalence (Yb.map g) := by
    have hxy : deg x.left ≤ deg y.left := by
      rcases hdegC g with h | ⟨h, -⟩
      · exact h.le
      · rw [h]
    let s : Telescoped (commaDeg (deg := deg) p d) :=
      withZ x (Zigzag.a (deg y.left)) (show deg x.left ≤ deg y.left from hxy)
    let t : Telescoped (commaDeg (deg := deg) p d) :=
      withZ y (Zigzag.a (deg y.left)) (show deg y.left ≤ deg y.left from le_rfl)
    let f : s ⟶ t := mkHom g le_rfl
    have hf := hYq f hg
    have hs := weakEquivalence_baseUnit hdegC h5 h5t h26 hT Y hY hZ s
    have ht := weakEquivalence_baseUnit hdegC h5 h5t h26 hT Y hY hZ t
    have hn := ((toBase (commaDeg (deg := deg) p d)).leftKanExtensionUnit Y).naturality f
    have : WeakEquivalence
        (((toBase (commaDeg (deg := deg) p d)).leftKanExtensionUnit Y).app s ≫ Yb.map g) := by
      have h' : WeakEquivalence (Y.map f ≫
          ((toBase (commaDeg (deg := deg) p d)).leftKanExtensionUnit Y).app t) := inferInstance
      rw [hn] at h'
      exact h'
    exact weakEquivalence_of_precomp
      (((toBase (commaDeg (deg := deg) p d)).leftKanExtensionUnit Y).app s) (Yb.map g)
  have : IsIso ((𝟭 (CostructuredArrow p d)).obj e).hom := inferInstanceAs (IsIso e.hom)
  have : ∀ x, IsIso ((𝟭 (CostructuredArrow p d)).obj (A.obj x)).hom :=
    fun x ↦ inferInstanceAs (IsIso (A.obj x).hom)
  have hκ := weakEquivalence_colimit_ι_keyStep h5 h5t h26 hT hdegC hA e he α β Y hY hZ hYb
    (fun x ↦ hb _ (isIso_map_left_of_isIso_hom p d _))
    (fun x ↦ hb _ (isIso_map_left_of_isIso_hom p d _))
    (hb _ (isIso_map_left_of_isIso_hom p d _))
    (hb _ (isIso_map_left_of_isIso_hom p d _))
  -- Transport along the final functor `Φ`.
  have : IsIso (colimit.pre X' Φ) := Functor.Final.colimit_pre_isIso _
  have := weakEquivalence_of_isIso (colimit.pre X' Φ)
  have h : WeakEquivalence (colimit.ι Y ((eColumn (deg := commaDeg (deg := deg) p d) e he).obj
      (Zigzag.a 0)) ≫ colimit.pre X' Φ) := inferInstance
  rw [colimit.ι_pre] at h
  exact h

end Telescoped

end ABCCofibrations
