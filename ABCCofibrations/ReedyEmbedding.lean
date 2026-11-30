/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ReedyOpen
public import ABCCofibrations.ReedyTransfer

/-!
# Restriction along open embeddings

Let `F : A ⥤ B` be fully faithful and injective on objects, with image closed
under sources of arrows (*open*). Then the latching category of `a` in `A` is
equivalent to the latching category of `F a` in `B`, so restriction along `F`
preserves Reedy cofibrancy and Reedy cofibrations. This generalizes
`OpenDiagramSubcategory`, and covers isomorphisms of categories and shifts of
the zigzag.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace OpenEmbedding

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (F : A ⥤ B)
  [F.Full] [F.Faithful] (hinj : ∀ a a' : A, F.obj a = F.obj a' → a = a')
  (hopen : ∀ {b : B} (a : A), (b ⟶ F.obj a) → ∃ a', F.obj a' = b)

include hinj in
/-- The latching-category comparison along `F`. -/
def latchingFunctor (a : A) : LatchingCategory a ⥤ LatchingCategory (F.obj a) where
  obj j := ⟨Over.mk (F.map j.obj.hom), fun h ↦ j.property (hinj _ _ h)⟩
  map g := ⟨Over.homMk (F.map g.hom.left) (by
    simp only [Over.mk_hom, ← F.map_comp, Over.w g.hom])⟩
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    simp
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    simp

instance (a : A) : (latchingFunctor F hinj a).Faithful where
  map_injective {_ _} g g' h := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact F.map_injective (congrArg (fun k ↦ k.hom.left) h)

instance (a : A) : (latchingFunctor F hinj a).Full where
  map_surjective {j k} g := by
    let g' : F.obj j.obj.left ⟶ F.obj k.obj.left := g.hom.left
    have hg : g' ≫ F.map k.obj.hom = F.map j.obj.hom := Over.w g.hom
    refine ⟨⟨Over.homMk (F.preimage g') (F.map_injective (by
      rw [Functor.map_comp, Functor.map_preimage]; exact hg))⟩, ?_⟩
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    simp [latchingFunctor, g']

omit [F.Faithful] in
include hopen in
lemma latchingFunctor_essSurj (a : A) : (latchingFunctor F hinj a).EssSurj where
  mem_essImage k := by
    obtain ⟨a', ha'⟩ := hopen a k.obj.hom
    let j : LatchingCategory a := ⟨Over.mk (F.preimage (eqToHom ha' ≫ k.obj.hom)), fun h ↦ by
      change a' = a at h
      subst h
      exact k.property ha'.symm⟩
    refine ⟨j, ⟨ObjectProperty.isoMk _ (Over.isoMk (eqToIso ha') ?_)⟩⟩
    simp [latchingFunctor, j]

include hopen in
lemma latchingFunctor_final (a : A) : (latchingFunctor F hinj a).Final := by
  have := latchingFunctor_essSurj F hinj hopen a
  have : (latchingFunctor F hinj a).IsEquivalence := { }
  exact Functor.final_of_isRightAdjoint _

variable {M : Type u₃} [Category.{v₃} M] (X : B ⥤ M)

include hinj hopen in
lemma hasColimit_latching (a : A) [HasColimit (latchingDiagram X (F.obj a))] :
    HasColimit (latchingDiagram (F ⋙ X) a) := by
  have := latchingFunctor_final F hinj hopen a
  exact Functor.Final.comp_hasColimit (latchingFunctor F hinj a)
    (G := latchingDiagram X (F.obj a))

omit [F.Full] [F.Faithful] in
lemma latchingMap_restrict (a : A) [HasColimit (latchingDiagram X (F.obj a))]
    [h : HasColimit (latchingFunctor F hinj a ⋙ latchingDiagram X (F.obj a))] :
    @latchingMap _ _ _ _ (F ⋙ X) a h =
      colimit.pre (latchingDiagram X (F.obj a)) (latchingFunctor F hinj a) ≫
        latchingMap X (F.obj a) := by
  let : HasColimit (latchingDiagram (F ⋙ X) a) := h
  apply colimit.hom_ext
  intro j
  have h₁ := colimit.ι_desc (latchingCocone (F ⋙ X) a) j
  have h₂ := colimit.ι_pre_assoc (latchingDiagram X (F.obj a)) (latchingFunctor F hinj a) j
    (latchingMap X (F.obj a))
  rw [ι_latchingMap] at h₂
  exact h₁.trans h₂.symm

variable [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

include hinj hopen in
/-- Restriction along an open embedding preserves Reedy cofibrancy. -/
theorem isReedyCofibrant [∀ b, HasColimit (latchingDiagram X b)] (hX : IsReedyCofibrant X) :
    ∃ (_ : ∀ a, HasColimit (latchingDiagram (F ⋙ X) a)), IsReedyCofibrant (F ⋙ X) := by
  have hC (a : A) := hasColimit_latching F hinj hopen X a
  refine ⟨hC, fun a ↦ ?_⟩
  have := latchingFunctor_final F hinj hopen a
  have hh : HasColimit (latchingFunctor F hinj a ⋙ latchingDiagram X (F.obj a)) := hC a
  let φ := colimit.pre (latchingDiagram X (F.obj a)) (latchingFunctor F hinj a)
  have : IsIso φ := Functor.Final.colimit_pre_isIso _
  obtain ⟨hL, hi⟩ := hX (F.obj a)
  have := cofibration_of_isIso (inv φ)
  have : IsCofibrant (colimit (latchingFunctor F hinj a ⋙ latchingDiagram X (F.obj a))) :=
    cofibrant_target (inv φ)
  refine ⟨this, ?_⟩
  have := cofibration_of_isIso φ
  change Cofibration (@latchingMap _ _ _ _ (F ⋙ X) a hh)
  rw [latchingMap_restrict]
  exact (inferInstance : Cofibration (φ ≫ latchingMap X (F.obj a)))

include hinj hopen in
/-- Restriction along an open embedding preserves Reedy cofibrations. -/
theorem isReedyCofibration {X Y : B ⥤ M} [∀ b, HasColimit (latchingDiagram X b)]
    [∀ b, HasColimit (latchingDiagram Y b)] {f : X ⟶ Y} (hf : IsReedyCofibration f) :
    ∃ (_ : ∀ a, HasColimit (latchingDiagram (F ⋙ X) a))
      (_ : ∀ a, HasColimit (latchingDiagram (F ⋙ Y) a)),
      IsReedyCofibration (Functor.whiskerLeft F f) := by
  obtain ⟨_, hX⟩ := isReedyCofibrant F hinj hopen X hf.1
  obtain ⟨_, hY⟩ := isReedyCofibrant F hinj hopen Y hf.2.1
  refine ⟨inferInstance, inferInstance, hX, hY, fun a ↦ ?_⟩
  have := latchingFunctor_final F hinj hopen a
  obtain ⟨Q, l, r, c, hQ, hl, hr, hc⟩ := hf.2.2 (F.obj a)
  obtain ⟨r', hQ', hr'⟩ := transfer_comparison (latchingFunctor F hinj a)
    (latchingNat f (F.obj a)) (latchingCocone X (F.obj a)) (latchingCocone Y (F.obj a)) hQ hr
  exact ⟨Q, l, r', c, hQ', hl, hr', hc⟩

end OpenEmbedding

end ABCCofibrations
