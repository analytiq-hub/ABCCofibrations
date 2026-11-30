/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ZigzagConstantTelescope
public import ABCCofibrations.ReedyBoundedPointwise
public import ABCCofibrations.Coproducts

/-! # Constructing zigzag diagrams

Tools for building diagrams `Z ⥤ M` on the zigzag `a 0 → b 0 ← a 1 → ⋯` from
their values and the two families of arrows, natural transformations between
them, and a practical criterion for Reedy cofibrancy: the values `X (a n)` are
cofibrant and the maps `X (a n) ⊔ X (a (n + 1)) ⟶ X (b n)` are cofibrations,
for any choice of coproduct. Every zigzag diagram with cofibrant values at the
`a n` has all latching colimits.

These are used for the telescope lemmas of
`docs/mathematics/homotopy-colimits-without-cf6.md` (§3, T2).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Zigzag

/-! ### Diagrams from data -/

section Mk

variable {M : Type u} [Category.{v} M] (A B : ℕ → M) (l : ∀ n, A n ⟶ B n)
  (r : ∀ n, A (n + 1) ⟶ B n)

/-- The values of the diagram. -/
def mkObj : Zigzag → M
  | a n => A n
  | b n => B n

theorem eq_of_a_le_a {n m : ℕ} (h : a n ≤ a m) : n = m := by
  change Le _ _ at h
  cases h
  rfl

theorem eq_of_b_le_b {n m : ℕ} (h : b n ≤ b m) : n = m := by
  change Le _ _ at h
  cases h
  rfl

theorem not_b_le_a {n m : ℕ} (h : b n ≤ a m) : False := by
  change Le _ _ at h
  cases h

theorem succ_of_a_le_b {n m : ℕ} (h : a n ≤ b m) (hne : n ≠ m) : n = m + 1 := by
  change Le _ _ at h
  cases h with
  | left => exact absurd rfl hne
  | right => rfl

/-- The arrows of the diagram. -/
def mkMap : ∀ (x y : Zigzag), x ≤ y → (mkObj A B x ⟶ mkObj A B y)
  | a n, a m, h => eqToHom (by rw [eq_of_a_le_a h])
  | b n, b m, h => eqToHom (by rw [eq_of_b_le_b h])
  | b _, a _, h => (not_b_le_a h).elim
  | a n, b m, h =>
    if hnm : n = m then eqToHom (congrArg A hnm) ≫ l m
    else eqToHom (congrArg A (succ_of_a_le_b h hnm)) ≫ r m

theorem mkMap_self (x : Zigzag) (h : x ≤ x) : mkMap A B l r x x h = 𝟙 _ := by
  cases x <;> simp [mkMap]

/-- In a composable pair of relations one of them is an equality. -/
theorem eq_or_eq_of_le_le {x y z : Zigzag} (hxy : x ≤ y) (hyz : y ≤ z) : x = y ∨ y = z := by
  change Le _ _ at hxy hyz
  cases hxy with
  | refl => exact Or.inl rfl
  | left n => cases hyz; exact Or.inr rfl
  | right n => cases hyz; exact Or.inr rfl

/-- The zigzag diagram with values `A n`, `B n` and arrows `l n : A n ⟶ B n`,
`r n : A (n + 1) ⟶ B n`. -/
def mk : Zigzag ⥤ M where
  obj := mkObj A B
  map {x y} f := mkMap A B l r x y (leOfHom f)
  map_id x := mkMap_self A B l r x _
  map_comp {x y z} f g := by
    rcases eq_or_eq_of_le_le (leOfHom f) (leOfHom g) with rfl | rfl
    · rw [mkMap_self, Category.id_comp]
    · rw [mkMap_self, Category.comp_id]

@[simp] theorem mk_obj_a (n : ℕ) : (mk A B l r).obj (a n) = A n := rfl

@[simp] theorem mk_obj_b (n : ℕ) : (mk A B l r).obj (b n) = B n := rfl

@[simp] theorem mk_map_left (n : ℕ) : (mk A B l r).map (homOfLE (a_le_b n)) = l n := by
  simp [mk, mkMap]

@[simp] theorem mk_map_right (n : ℕ) : (mk A B l r).map (homOfLE (a_succ_le_b n)) = r n := by
  simp [mk, mkMap]

end Mk

/-! ### Natural transformations from data -/

section NatTrans

variable {M : Type u} [Category.{v} M] {F G : Zigzag ⥤ M}
  (fa : ∀ n, F.obj (a n) ⟶ G.obj (a n)) (fb : ∀ n, F.obj (b n) ⟶ G.obj (b n))
  (hl : ∀ n, F.map (homOfLE (a_le_b n)) ≫ fb n = fa n ≫ G.map (homOfLE (a_le_b n)))
  (hr : ∀ n, F.map (homOfLE (a_succ_le_b n)) ≫ fb n = fa (n + 1) ≫ G.map (homOfLE (a_succ_le_b n)))

/-- The components of a natural transformation of zigzag diagrams. -/
def homMkApp : ∀ x, F.obj x ⟶ G.obj x
  | a n => fa n
  | b n => fb n

/-- A natural transformation of zigzag diagrams, from its components and the
two families of naturality squares. -/
def homMk : F ⟶ G where
  app := homMkApp fa fb
  naturality {x y} f := by
    have hf := leOfHom f
    change Le x y at hf
    cases hf with
    | refl =>
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp
    | left n =>
      obtain rfl : f = homOfLE (a_le_b n) := Subsingleton.elim _ _
      exact hl n
    | right n =>
      obtain rfl : f = homOfLE (a_succ_le_b n) := Subsingleton.elim _ _
      exact hr n

@[simp] theorem homMk_app_a (n : ℕ) : (homMk fa fb hl hr).app (a n) = fa n := rfl

@[simp] theorem homMk_app_b (n : ℕ) : (homMk fa fb hl hr).app (b n) = fb n := rfl

end NatTrans

/-! ### Latching objects and Reedy cofibrancy -/

section Reedy

theorem latching_a_isEmpty (n : ℕ) : IsEmpty (LatchingCategory (a n)) := by
  refine ⟨fun k ↦ k.property ?_⟩
  have h : Le k.obj.left (a n) := leOfHom k.obj.hom
  generalize k.obj.left = x at h ⊢
  cases h
  rfl

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- A cocone with vertex `⊥` on a diagram indexed by an empty category. -/
noncomputable def emptyCocone {J : Type*} [Category J] [IsEmpty J] (F : J ⥤ M) : Cocone F where
  pt := ⊥_ M
  ι := { app := fun j ↦ isEmptyElim j, naturality := fun j ↦ isEmptyElim j }

/-- The initial object is a colimit of a diagram indexed by an empty category. -/
noncomputable def isColimitEmptyCocone {J : Type*} [Category J] [IsEmpty J] (F : J ⥤ M) :
    IsColimit (emptyCocone F) where
  desc s := initial.to s.pt
  fac _ j := isEmptyElim j
  uniq _ _ _ := initial.hom_ext _ _

/-- A zigzag diagram with cofibrant values at the `a n` has all latching colimits. -/
theorem hasColimit_latching (X : Zigzag ⥤ M) (hX : ∀ n, IsCofibrant (X.obj (a n)))
    (d : Zigzag) : HasColimit (latchingDiagram X d) := by
  cases d with
  | a n =>
    have := latching_a_isEmpty n
    exact ⟨⟨⟨_, isColimitEmptyCocone _⟩⟩⟩
  | b n =>
    let F := latchingPair n ⋙ latchingDiagram X (b n)
    have : IsCofibrant (F.obj ⟨.left⟩) := hX n
    have : IsCofibrant (F.obj ⟨.right⟩) := hX (n + 1)
    have : HasColimit (pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)) := hasBinaryCoproduct _ _
    have : HasColimit F := hasColimit_of_iso (diagramIsoPair F)
    have : HasColimit ((latchingPair n).asEquivalence.functor ⋙ latchingDiagram X (b n)) := this
    exact hasColimit_of_equivalence_comp (latchingPair n).asEquivalence

/-- A practical criterion for Reedy cofibrancy of a zigzag diagram: the values at
the `a n` are cofibrant, and for some coproduct `K` of `X (a n)` and
`X (a (n + 1))`, the induced map `K ⟶ X (b n)` is a cofibration. -/
theorem isReedyCofibrant_of (X : Zigzag ⥤ M) [∀ d, HasColimit (latchingDiagram X d)]
    (hA : ∀ n, IsCofibrant (X.obj (a n)))
    (hB : ∀ n, ∃ (K : M) (u : X.obj (a n) ⟶ K) (v : X.obj (a (n + 1)) ⟶ K)
      (_ : IsColimit (BinaryCofan.mk u v)) (c : K ⟶ X.obj (b n)),
        u ≫ c = X.map (homOfLE (a_le_b n)) ∧ v ≫ c = X.map (homOfLE (a_succ_le_b n)) ∧
          Cofibration c) :
    IsReedyCofibrant X := by
  intro d
  cases d with
  | a n =>
    have := latching_a_isEmpty n
    let e : latchingObj X (a n) ≅ ⊥_ M :=
      (colimit.isColimit _).coconePointUniqueUpToIso (isColimitEmptyCocone _)
    have : Cofibration e.inv := cofibration_of_isIso _
    have hL : IsCofibrant (latchingObj X (a n)) := cofibrant_target e.inv
    refine ⟨hL, ?_⟩
    have : Cofibration e.hom := cofibration_of_isIso _
    have := hA n
    have hcof : Cofibration (initial.to (X.obj (a n))) := by
      rwa [isCofibrant_iff] at this
    have heq : latchingMap X (a n) = e.hom ≫ initial.to _ :=
      colimit.hom_ext (fun j ↦ isEmptyElim j)
    rw [heq]
    infer_instance
  | b n =>
    obtain ⟨K, u, v, hK, c, hu, hv, hc⟩ := hB n
    let hL := isColimitLatchingCofan X n
    let e := hL.coconePointUniqueUpToIso hK
    have := hA n
    have := hA (n + 1)
    have hsq := IsPushout.of_is_coproduct' hL initialIsInitial
    have : Cofibration (initialIsInitial.to ((latchingDiagram X (b n)).obj (latchingLeft n))) := by
      have h : IsCofibrant (X.obj (a n)) := hA n
      rwa [isCofibrant_iff] at h
    have : IsCofibrant ((latchingDiagram X (b n)).obj (latchingRight n)) := hA (n + 1)
    have : Cofibration (colimit.ι (latchingDiagram X (b n)) (latchingRight n)) :=
      cofibration_of_isPushout hsq
    have hLc : IsCofibrant (latchingObj X (b n)) :=
      cofibrant_target (colimit.ι (latchingDiagram X (b n)) (latchingRight n))
    refine ⟨hLc, ?_⟩
    have : IsCofibrant (BinaryCofan.mk (colimit.ι (latchingDiagram X (b n)) (latchingLeft n))
        (colimit.ι (latchingDiagram X (b n)) (latchingRight n))).pt := hLc
    have : Cofibration e.hom := cofibration_of_isIso _
    have heq : latchingMap X (b n) = e.hom ≫ c := by
      refine BinaryCofan.IsColimit.hom_ext hL ?_ ?_
      · change colimit.ι _ (latchingLeft n) ≫ _ = colimit.ι _ (latchingLeft n) ≫ _
        rw [ι_latchingMap]
        have h1 := hL.comp_coconePointUniqueUpToIso_hom hK ⟨.left⟩
        change colimit.ι _ (latchingLeft n) ≫ e.hom = u at h1
        rw [reassoc_of% h1, hu]
        rfl
      · change colimit.ι _ (latchingRight n) ≫ _ = colimit.ι _ (latchingRight n) ≫ _
        rw [ι_latchingMap]
        have h1 := hL.comp_coconePointUniqueUpToIso_hom hK ⟨.right⟩
        change colimit.ι _ (latchingRight n) ≫ e.hom = v at h1
        rw [reassoc_of% h1, hv]
        rfl
    rw [heq]
    infer_instance

end Reedy

end Zigzag

end ABCCofibrations
