/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.TelescopedResolution
public import ABCCofibrations.DeformationColimits

/-! # Right legs of telescopes of restricted diagrams

Let `X` be a Reedy cofibrant diagram on the telescope `T(E)` that inverts every
arrow which is the identity in the `E`-coordinate ("restricted"). Then each right
leg `(Lan_π X) (a (n + 1)) ⟶ (Lan_π X) (b n)` of its telescope is a weak
equivalence (`weakEquivalence_lan_map_right`).

The comma category `(π ↓ b n)` deforms onto `(π ↓ a (n + 1))`: `G` moves an object
to the column over `b n`, `H` moves it to the column over `a (n + 1)`, and both
transformations are identities in the `E`-coordinate. The deformation lemma
(`weakEquivalence_colimit_pre_of_deformation`) applies. CF6 is not used.

This supports steps 3 and 4 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Telescoped

variable {E : Type} [SmallCategory E] {deg : E → ℕ}

/-- A morphism of the telescope from its two coordinates. -/
def mkHom {s t : Telescoped deg} (f : s.obj.1 ⟶ t.obj.1) (h : s.obj.2 ≤ t.obj.2) : s ⟶ t :=
  ObjectProperty.homMk (f, homOfLE h)

@[simp] theorem mkHom_hom_fst {s t : Telescoped deg} (f : s.obj.1 ⟶ t.obj.1)
    (h : s.obj.2 ≤ t.obj.2) : (mkHom f h).hom.1 = f := rfl

theorem hom_ext' {s t : Telescoped deg} {f g : s ⟶ t} (h : f.hom.1 = g.hom.1) : f = g := by
  apply ObjectProperty.hom_ext
  exact Prod.ext h (Subsingleton.elim _ _)

@[reassoc (attr := simp)]
theorem mkHom_comp {s t r : Telescoped deg} (f : s.obj.1 ⟶ t.obj.1) (h : s.obj.2 ≤ t.obj.2)
    (f' : t.obj.1 ⟶ r.obj.1) (h' : t.obj.2 ≤ r.obj.2) :
    mkHom f h ≫ mkHom f' h' = mkHom (f ≫ f') (h.trans h') :=
  hom_ext' rfl

/-- An object of the telescope with a new zigzag coordinate. -/
def withZ (x : E) (z : Zigzag) (h : deg x ≤ Zigzag.index z) : Telescoped deg := ⟨(x, z), h⟩

section Legs

variable (n : ℕ)

/-- The degree bound in the comma category over `b n`. -/
theorem deg_le_of_comma_b (j : CostructuredArrow (proj deg) (Zigzag.b n)) :
    deg j.left.obj.1 ≤ Zigzag.index (Zigzag.b n) :=
  j.left.property.trans (Zigzag.index_mono (leOfHom (j.hom : j.left.obj.2 ⟶ Zigzag.b n)))

/-- The inclusion `(π ↓ a (n + 1)) ⥤ (π ↓ b n)`. -/
abbrev legInclusion : CostructuredArrow (proj deg) (Zigzag.a (n + 1)) ⥤
    CostructuredArrow (proj deg) (Zigzag.b n) :=
  CostructuredArrow.map (homOfLE (Zigzag.a_succ_le_b n))

instance : (legInclusion (deg := deg) n).Faithful where
  map_injective {_ _} f g h := by
    apply CostructuredArrow.hom_ext
    exact congrArg (fun k ↦ k.left) h

instance : (legInclusion (deg := deg) n).Full where
  map_surjective {_ _} f :=
    ⟨CostructuredArrow.homMk f.left (Subsingleton.elim _ _), rfl⟩

theorem legInclusion_injective (j j' : CostructuredArrow (proj deg) (Zigzag.a (n + 1)))
    (h : (legInclusion n).obj j = (legInclusion n).obj j') : j = j' := by
  obtain ⟨l, ⟨⟨⟩⟩, f⟩ := j
  obtain ⟨l', ⟨⟨⟩⟩, f'⟩ := j'
  have hl : l = l' := congrArg Comma.left h
  subst hl
  obtain rfl : f = f' := Subsingleton.elim _ _
  rfl

theorem legInclusion_open {k : CostructuredArrow (proj deg) (Zigzag.b n)}
    (j : CostructuredArrow (proj deg) (Zigzag.a (n + 1))) (f : k ⟶ (legInclusion n).obj j) :
    ∃ j', (legInclusion n).obj j' = k := by
  have hk : k.left.obj.2 ≤ Zigzag.a (n + 1) :=
    (leOfHom ((proj deg).map f.left)).trans (leOfHom j.hom)
  refine ⟨CostructuredArrow.mk (Y := k.left) (homOfLE hk : (proj deg).obj k.left ⟶ _), ?_⟩
  obtain ⟨l, ⟨⟨⟩⟩, g⟩ := k
  change CostructuredArrow.mk _ = CostructuredArrow.mk g
  congr 1

/-- An object over `b n` lies over `a (n + 1)` exactly when its column is `a (n + 1)`. -/
theorem eq_of_comma_a (j : CostructuredArrow (proj deg) (Zigzag.a (n + 1))) :
    j.left.obj.2 = Zigzag.a (n + 1) := by
  have h : Zigzag.Le j.left.obj.2 (Zigzag.a (n + 1)) := leOfHom j.hom
  generalize j.left.obj.2 = x at h ⊢
  cases h
  rfl

/-- `G`: move to the column over `b n`. -/
def legG : CostructuredArrow (proj deg) (Zigzag.b n) ⥤ CostructuredArrow (proj deg) (Zigzag.b n)
    where
  obj j := CostructuredArrow.mk (Y := withZ j.left.obj.1 (Zigzag.b n) (deg_le_of_comma_b n j))
    (𝟙 (Zigzag.b n))
  map f := CostructuredArrow.homMk (mkHom f.left.hom.1 le_rfl) (Subsingleton.elim _ _)
  map_id _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' (by simp; rfl)
  map_comp _ _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' (by simp)

/-- `H`: move to the column over `a (n + 1)`. -/
def legH : CostructuredArrow (proj deg) (Zigzag.b n) ⥤
    CostructuredArrow (proj deg) (Zigzag.a (n + 1)) where
  obj j := CostructuredArrow.mk (Y := withZ j.left.obj.1 (Zigzag.a (n + 1))
    (deg_le_of_comma_b n j)) (𝟙 (Zigzag.a (n + 1)))
  map f := CostructuredArrow.homMk (mkHom f.left.hom.1 le_rfl) (Subsingleton.elim _ _)
  map_id _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' (by simp; rfl)
  map_comp _ _ := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' (by simp)

/-- `𝟭 ⟶ G`. -/
def legα : 𝟭 _ ⟶ legG (deg := deg) n where
  app j := CostructuredArrow.homMk (mkHom (𝟙 _) (leOfHom j.hom)) (Subsingleton.elim _ _)
  naturality _ _ f := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' (by simp [legG])

/-- `H ⋙ ι ⟶ G`. -/
def legγ : legH (deg := deg) n ⋙ legInclusion n ⟶ legG n where
  app j := CostructuredArrow.homMk (mkHom (𝟙 _) (Zigzag.a_succ_le_b n)) (Subsingleton.elim _ _)
  naturality _ _ f := by
    apply CostructuredArrow.hom_ext
    exact hom_ext' (by simp [legG, legH])

/-- `ι ⋙ H ≅ 𝟭`. -/
def legθ : legInclusion (deg := deg) n ⋙ legH n ≅ 𝟭 _ :=
  NatIso.ofComponents (fun j ↦
    { hom := CostructuredArrow.homMk (mkHom (𝟙 _) (eq_of_comma_a n j).symm.le)
        (Subsingleton.elim _ _)
      inv := CostructuredArrow.homMk (mkHom (𝟙 _) (eq_of_comma_a n j).le)
        (Subsingleton.elim _ _)
      hom_inv_id := by
        apply CostructuredArrow.hom_ext
        exact hom_ext' (by simp)
      inv_hom_id := by
        apply CostructuredArrow.hom_ext
        exact hom_ext' (by simp) })
    (fun f ↦ by
      apply CostructuredArrow.hom_ext
      exact hom_ext' (by
        simp only [legH, CostructuredArrow.mk_left, Functor.comp_obj,
          CostructuredArrow.map_obj_left, Functor.id_obj, Functor.comp_map,
          CostructuredArrow.map_map_left, CostructuredArrow.comp_left,
          CostructuredArrow.homMk_left, mkHom_comp, Category.comp_id, mkHom_hom_fst,
          Functor.id_map, ObjectProperty.FullSubcategory.comp_hom, prod_comp]
        exact (Category.id_comp _).symm))

end Legs

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- **Right legs.** For a restricted Reedy cofibrant diagram on `T(E)`, the right
legs of the telescope `Lan_π X` are weak equivalences. Only CF5 and two out of six
are used beyond CF1–CF4. -/
theorem weakEquivalence_lan_map_right (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (h26 : ∀ {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      WeakEquivalence (f ≫ g) → WeakEquivalence (g ≫ h) → WeakEquivalence h)
    (hdeg : ∀ {x y : E} (f : x ⟶ y), deg x < deg y ∨ ∃ h : x = y, f = eqToHom h)
    (X : Telescoped deg ⥤ M) [∀ t, HasColimit (latchingDiagram X t)] (hX : IsReedyCofibrant X)
    (hZ : ∀ {s t : Telescoped deg} (f : s ⟶ t), s.obj.1 = t.obj.1 → WeakEquivalence (X.map f))
    [(proj deg).HasPointwiseLeftKanExtension X] (n : ℕ) :
    WeakEquivalence (((proj deg).leftKanExtension X).map (homOfLE (Zigzag.a_succ_le_b n))) := by
  obtain ⟨_, hY⟩ := isReedyCofibrant_comma (proj deg) (tdeg deg) (fun f ↦ tdeg_cond hdeg f) X
    (d₂ := Zigzag.b n) hX
  have : HasColimit (legInclusion (deg := deg) n ⋙ CostructuredArrow.proj (proj deg)
      (Zigzag.b n) ⋙ X) :=
    inferInstanceAs (HasColimit (CostructuredArrow.proj (proj deg) (Zigzag.a (n + 1)) ⋙ X))
  obtain ⟨_, _, hpre⟩ := weakEquivalence_colimit_pre_of_deformation h5 h5t h26
    (Zigzag.index (Zigzag.b n) + 2) (F := CostructuredArrow (proj deg) (Zigzag.b n))
    (F' := CostructuredArrow (proj deg) (Zigzag.a (n + 1))) (fun j ↦ tdeg deg j.left)
    (hdeg_comma (proj deg) (tdeg deg) (fun f ↦ tdeg_cond hdeg f))
    (fun j ↦ tdeg_comma_lt _ j) (legInclusion n) (legInclusion_injective n)
    (fun j f ↦ legInclusion_open n j f) (legG n) (legH n) (legθ n) (legα n) (legγ n)
    (CostructuredArrow.proj (proj deg) (Zigzag.b n) ⋙ X) hY
    (fun j ↦ hZ _ rfl) (fun j ↦ hZ _ rfl)
  have heq := leftKanExtension_map_comp_iso (proj deg) X (homOfLE (Zigzag.a_succ_le_b n))
  have : WeakEquivalence (((proj deg).leftKanExtension X).map (homOfLE (Zigzag.a_succ_le_b n)) ≫
      ((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.b n)).hom) := by
    rw [heq]
    have := weakEquivalence_of_isIso
      ((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.a (n + 1))).hom
    exact inferInstanceAs (WeakEquivalence
      (((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.a (n + 1))).hom ≫
        colimit.pre (CostructuredArrow.proj (proj deg) (Zigzag.b n) ⋙ X) (legInclusion n)))
  have := weakEquivalence_of_isIso ((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.b n)).hom
  exact weakEquivalence_of_postcomp _ ((proj deg).leftKanExtensionObjIsoColimit X (Zigzag.b n)).hom

end Telescoped

end ABCCofibrations
