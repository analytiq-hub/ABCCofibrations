/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ReedyBoundedMaps
public import ABCCofibrations.ReedyBoundedFactorization
public import ABCCofibrations.ReedyStructure

/-! # The zigzag category and mapping telescopes without CF6

The poset `Z`

  `a 0 → b 0 ← a 1 → b 1 ← a 2 → ⋯`

is a direct category in which every object has degree `0` (the `a n`) or `1`
(the `b n`). A Reedy cofibrant `Z`-diagram `P` is a sequence of cofibrant
objects `P (a n)` with cofibrations `P (a n) ⊔ P (a (n+1)) ⟶ P (b n)`; its
colimit is the mapping telescope. Because the degree is bounded by `2`, the
bounded Reedy theory applies, and only CF1–CF4 together with CF5 are used:
CF6 is never invoked.

`Zigzag.proj : Z ⥤ ℕ` sends `a n ↦ n` and `b n ↦ n + 1`. A sequence `Y : ℕ ⥤ M`
pulls back to the zigzag diagram with identities at the `a (n+1) → b n`
arrows; a Reedy cofibrant replacement of this pullback is a choice of mapping
cylinders, and its colimit is the telescope of `Y`.

See `docs/mathematics/homotopy-colimits-without-cf6.md` (§3, item T1).
-/

@[expose] public section

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

/-- The objects of the zigzag `a 0 → b 0 ← a 1 → b 1 ← ⋯`. -/
inductive Zigzag : Type
  | a (n : ℕ)
  | b (n : ℕ)
  deriving DecidableEq

namespace Zigzag

/-- The generating order relation: `a n ≤ b n` and `a (n + 1) ≤ b n`. -/
inductive Le : Zigzag → Zigzag → Prop
  | refl (x : Zigzag) : Le x x
  | left (n : ℕ) : Le (a n) (b n)
  | right (n : ℕ) : Le (a (n + 1)) (b n)

instance : PartialOrder Zigzag where
  le := Le
  le_refl := Le.refl
  le_trans := by
    intro x y z hxy hyz
    cases hxy with
    | refl => exact hyz
    | left n => cases hyz; exact Le.left n
    | right n => cases hyz; exact Le.right n
  le_antisymm := by
    intro x y hxy hyx
    cases hxy with
    | refl => rfl
    | left n => cases hyx
    | right n => cases hyx

theorem a_le_b (n : ℕ) : a n ≤ b n := Le.left n

theorem a_succ_le_b (n : ℕ) : a (n + 1) ≤ b n := Le.right n

/-- The degree: `0` on the `a n`, `1` on the `b n`. -/
def deg : Zigzag → ℕ
  | a _ => 0
  | b _ => 1

theorem deg_lt_two (x : Zigzag) : deg x < 2 := by
  cases x <;> simp [deg]

/-- Every relation is an equality or strictly raises the degree. -/
theorem eq_or_deg_lt {x y : Zigzag} (h : x ≤ y) : x = y ∨ deg x < deg y := by
  change Le x y at h
  cases h with
  | refl => exact Or.inl rfl
  | left n => exact Or.inr (by simp [deg])
  | right n => exact Or.inr (by simp [deg])

/-- The degree condition of a direct category. -/
theorem deg_cond {x y : Zigzag} (f : x ⟶ y) :
    deg x < deg y ∨ ∃ h : x = y, f = eqToHom h := by
  rcases eq_or_deg_lt (leOfHom f) with rfl | h
  · exact Or.inr ⟨rfl, Subsingleton.elim _ _⟩
  · exact Or.inl h

instance : IsDirect Zigzag := ⟨⟨deg, deg_cond⟩⟩

/-- The index in `ℕ`: `a n ↦ n` and `b n ↦ n + 1`. -/
def index : Zigzag → ℕ
  | a n => n
  | b n => n + 1

theorem index_mono : Monotone index := by
  intro x y h
  change Le x y at h
  cases h <;> simp [index]

/-- The projection `π : Z ⥤ ℕ`, along which sequences pull back to zigzags. -/
def proj : Zigzag ⥤ ℕ := index_mono.functor

@[simp] theorem proj_obj_a (n : ℕ) : proj.obj (a n) = n := rfl

@[simp] theorem proj_obj_b (n : ℕ) : proj.obj (b n) = n + 1 := rfl

section Telescope

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- **T1 (existence).** A Reedy cofibrant zigzag diagram has a cofibrant colimit.
Only CF5(1) is used beyond CF1–CF4. -/
theorem exists_colimit (h5 : CoproductCofibrationAxiom.{0} M) (X : Zigzag ⥤ M)
    [∀ d, HasColimit (latchingDiagram X d)] (hX : IsReedyCofibrant X) :
    ∃ _ : HasColimit X, IsCofibrant (colimit X) :=
  reedyCofibrant_colimit_bounded h5 2 Zigzag deg (fun f ↦ deg_cond f) deg_lt_two X hX

/-- **T1 (cofibrations).** The colimit of a Reedy cofibration of zigzag diagrams
is a cofibration. Only CF5(1) is used beyond CF1–CF4. -/
theorem cofibration_colimMap (h5 : CoproductCofibrationAxiom.{0} M) {X Y : Zigzag ⥤ M}
    [∀ d, HasColimit (latchingDiagram X d)] [∀ d, HasColimit (latchingDiagram Y d)]
    (f : X ⟶ Y) (hf : IsReedyCofibration f) :
    ∃ (_ : HasColimit X) (_ : HasColimit Y), Cofibration (colimMap f) :=
  reedyCofibration_colimMap_bounded h5 2 Zigzag deg (fun g ↦ deg_cond g) deg_lt_two X Y f hf

/-- **T1 (homotopy invariance).** A levelwise weak equivalence of Reedy cofibrant
zigzag diagrams induces a weak equivalence of telescopes. Only CF5 is used
beyond CF1–CF4. -/
theorem weakEquivalence_colimMap (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M) {X Y : Zigzag ⥤ M}
    [∀ d, HasColimit (latchingDiagram X d)] [∀ d, HasColimit (latchingDiagram Y d)]
    (f : X ⟶ Y) (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y)
    (hf : ∀ d, WeakEquivalence (f.app d)) :
    ∃ (_ : HasColimit X) (_ : HasColimit Y), WeakEquivalence (colimMap f) :=
  reedyCofibrant_colimMap_weakEquivalence_bounded h5 h5t 2 Zigzag deg (fun g ↦ deg_cond g)
    deg_lt_two X Y f hX hY hf

/-- Every zigzag diagram has a Reedy cofibrant replacement. For the pullback of a
sequence along `proj`, this is a choice of mapping cylinders. Only CF5(1) is
used beyond CF1–CF4. -/
theorem exists_reedyReplacement (h5 : CoproductCofibrationAxiom.{0} M) (Y : Zigzag ⥤ M) :
    ∃ (P : Zigzag ⥤ M) (_ : ∀ d, HasColimit (latchingDiagram P d)) (r : P ⟶ Y),
      IsReedyCofibrant P ∧ ∀ d, WeakEquivalence (r.app d) := by
  obtain ⟨P, _, _, r, hi, hr, -⟩ := reedy_factorization_bounded h5 2 Zigzag deg
    (fun g ↦ deg_cond g) deg_lt_two (⊥_ (ReedyDiagram Zigzag M) : Zigzag ⥤ M) Y
    ReedyDiagram.isReedyCofibrant_initial
    (initial.to (Y : ReedyDiagram Zigzag M))
  exact ⟨P, inferInstance, r, hi.2.1, hr⟩

end Telescope

end Zigzag

end ABCCofibrations
