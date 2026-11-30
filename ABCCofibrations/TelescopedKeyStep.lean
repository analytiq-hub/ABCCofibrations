/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedSequence
public import ABCCofibrations.ContractionSequences

/-! # The key step on a telescope (P4 for `T(C)`)

Let `C` be a direct category with a contraction `(A, α, β)` onto an object `e` of
degree `0`, with `deg (A x) ≤ deg x + 1`. Let `X` be a restricted Reedy cofibrant
diagram on `T(C)` whose base `X̄ = Lan_pr X` inverts the maps of Lemma K′. Assuming
T3c and two out of six, `X (e, a 0) ⟶ colim X` is a weak equivalence
(`weakEquivalence_colimit_ι_keyStep`). CF6 is not used.

The column `z ↦ X (e, z)` is a homotopically constant Reedy cofibrant zigzag. The
unit `X (e, z) ⟶ (Lan_π X) z` is a lift of the inclusion of the constant sequence
at `X̄ e` into the sequence of truncated colimits of `X̄`, which is a telescopic
weak equivalence by Lemma K′ up to shift. So the column and `X` have weakly
equivalent telescopes, and T3 for the column finishes the proof.

This assembles steps 3–5 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Telescoped

variable {C : Type} [SmallCategory C] {deg : C → ℕ}

section Column

variable (e : C) (he : deg e = 0)

/-- The column `z ↦ (e, z)` of the telescope. -/
def eColumn : Zigzag ⥤ Telescoped deg where
  obj z := withZ e z (by rw [he]; exact Nat.zero_le _)
  map g := mkHom (𝟙 e) (leOfHom g)
  map_id _ := hom_ext' rfl
  map_comp _ _ := hom_ext' (Category.id_comp _).symm

variable (hdeg : ∀ {x y : C} (f : x ⟶ y), deg x < deg y ∨ ∃ h : x = y, f = eqToHom h)

include he hdeg in
theorem eq_of_hom_e {y : C} (g : y ⟶ e) : ∃ h : y = e, g = eqToHom h := by
  rcases hdeg g with h | h
  · omega
  · exact h

instance : (eColumn e he).Faithful where
  map_injective {_ _} _ _ _ := Subsingleton.elim _ _

include hdeg in
theorem eColumn_full : (eColumn (deg := deg) e he).Full where
  map_surjective {z z'} f := ⟨homOfLE (leOfHom f.hom.2), hom_ext' (by
    obtain ⟨_, hg⟩ := eq_of_hom_e e he hdeg f.hom.1
    simp only [eColumn, mkHom_hom_fst]
    rw [hg]
    rfl)⟩

theorem eColumn_injective (z z' : Zigzag) (h : (eColumn (deg := deg) e he).obj z =
    (eColumn e he).obj z') : z = z' :=
  congrArg (fun t ↦ t.obj.2) h

include hdeg in
theorem eColumn_open {t : Telescoped deg} (z : Zigzag) (f : t ⟶ (eColumn e he).obj z) :
    ∃ z', (eColumn e he).obj z' = t := by
  obtain ⟨h, -⟩ := eq_of_hom_e e he hdeg f.hom.1
  obtain ⟨⟨x, z'⟩, hx⟩ := t
  dsimp at h
  subst h
  exact ⟨z', rfl⟩

end Column

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory ContractionSeq

/-- **The key step on `T(C)`.** Assume T3c and two out of six. For a restricted
Reedy cofibrant diagram on `T(C)` whose base inverts the maps of Lemma K′,
`X (e, a 0) ⟶ colim X` is a weak equivalence. Only CF5 is used beyond CF1–CF4. -/
theorem weakEquivalence_colimit_ι_keyStep (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hT : Zigzag.ConstantTelescopeAxiom M)
    (hdeg : ∀ {x y : C} (f : x ⟶ y), deg x < deg y ∨ ∃ h : x = y, f = eqToHom h)
    {A : C ⥤ C} (hA : ∀ x, deg (A.obj x) ≤ deg x + 1) (e : C) (he : deg e = 0)
    (α : 𝟭 C ⟶ A) (β : (Functor.const C).obj e ⟶ A)
    (X : Telescoped deg ⥤ M) [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X)
    (hZ : ∀ {s t : Telescoped deg} (f : s ⟶ t), s.obj.1 = t.obj.1 → WeakEquivalence (X.map f))
    [(toBase deg).HasPointwiseLeftKanExtension X]
    [∀ x, HasColimit (latchingDiagram ((toBase deg).leftKanExtension X) x)]
    (hXb : IsReedyCofibrant ((toBase deg).leftKanExtension X))
    (hAα : ∀ x, WeakEquivalence (((toBase deg).leftKanExtension X).map (A.map (α.app x))))
    (hAβ : ∀ x, WeakEquivalence (((toBase deg).leftKanExtension X).map (A.map (β.app x))))
    (hαe : WeakEquivalence (((toBase deg).leftKanExtension X).map (α.app e)))
    (hαAe : WeakEquivalence (((toBase deg).leftKanExtension X).map (α.app (A.obj e))))
    [HasColimit X] :
    WeakEquivalence (colimit.ι X ((eColumn e he).obj (Zigzag.a 0))) := by
  let Xb := (toBase deg).leftKanExtension X
  have (n : ℕ) : HasColimit ((degreeBelow deg n).ι ⋙ Xb) :=
    (truncation_colimit hdeg h5 Xb hXb n).1
  -- Lemma K′ up to shift for the base.
  have hK := seqTelWE_ι_of_weakContraction hdeg h5 h5t h26 hA e he α β Xb hXb hAα hAβ hαe hαAe
  -- The telescope and its presentation of the sequence.
  obtain ⟨_, _, hL⟩ := reedyCofibrant_lan hdeg h5 X hX
  let L := (proj deg).leftKanExtension X
  have hr := weakEquivalence_toBaseSeq h5 h5t h26 hT hdeg X hX hZ hXb
  -- The column.
  let ce := eColumn (deg := deg) e he
  have := eColumn_full e he hdeg
  obtain ⟨_, hE⟩ := OpenEmbedding.isReedyCofibrant ce (eColumn_injective e he)
    (fun z f ↦ eColumn_open e he hdeg z f) X hX
  let j : ce ⋙ X ⟶ L :=
    { app := fun z ↦ ((proj deg).leftKanExtensionUnit X).app (ce.obj z)
      naturality := fun z z' g ↦ ((proj deg).leftKanExtensionUnit X).naturality (ce.map g) }
  let rE : ce ⋙ X ⟶ Zigzag.proj ⋙ (Functor.const ℕ).obj (Xb.obj e) :=
    { app := fun z ↦ ((toBase deg).leftKanExtensionUnit X).app (ce.obj z)
      naturality := fun z z' g ↦ by
        have h := ((toBase deg).leftKanExtensionUnit X).naturality (ce.map g)
        simp only [Functor.comp_map] at h ⊢
        rw [h]
        change _ ≫ Xb.map (𝟙 e) = _ ≫ 𝟙 _
        rw [CategoryTheory.Functor.map_id] }
  have hrE (z : Zigzag) : WeakEquivalence (rE.app z) :=
    weakEquivalence_baseUnit hdeg h5 h5t h26 hT X hX hZ (ce.obj z)
  let Lj : Zigzag.Lift M (Functor.whiskerLeft Zigzag.proj (constι deg Xb e he)) :=
    ⟨ce ⋙ X, L, hE, hL, rE, toBaseSeq X, hrE, hr, j, by
      ext z
      exact toBaseSeq_fac X (ce.obj z)⟩
  obtain ⟨_, -⟩ := Zigzag.exists_colimit h5 (ce ⋙ X) hE
  obtain ⟨_, -⟩ := Zigzag.exists_colimit h5 L hL
  have hj : WeakEquivalence (colimMap j) := hK.colimMap h5 h5t Lj
  -- T3 for the column.
  have hcol := Zigzag.weakEquivalence_colimit_ι_of_homotopicallyConstant h5 h5t hT (ce ⋙ X) hE
    (fun n ↦ hZ _ rfl) (fun n ↦ hZ _ rfl)
  have hιL : WeakEquivalence (j.app (Zigzag.a 0) ≫ colimit.ι L (Zigzag.a 0)) := by
    rw [← ι_colimMap]
    infer_instance
  have hcomp := Functor.ι_colimitIsoOfIsLeftKanExtension_hom L
    ((proj deg).leftKanExtensionUnit X) (ce.obj (Zigzag.a 0))
  have := weakEquivalence_of_isIso
    (L.colimitIsoOfIsLeftKanExtension ((proj deg).leftKanExtensionUnit X)).hom
  have h' : WeakEquivalence ((j.app (Zigzag.a 0) ≫ colimit.ι L (Zigzag.a 0)) ≫
      (L.colimitIsoOfIsLeftKanExtension ((proj deg).leftKanExtensionUnit X)).hom) :=
    inferInstance
  rw [← hcomp, ← Category.assoc]
  exact h'

end Telescoped

end ABCCofibrations
