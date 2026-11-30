/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ZigzagHomotopicallyConstant
public import ABCCofibrations.ReedyEmbedding

/-! # Tails of telescopes

The shift `σ : Z ⥤ Z`, `a n ↦ a (n + 1)`, `b n ↦ b (n + 1)`, is an open embedding,
so `σ ⋙ P` is Reedy cofibrant when `P` is. If the first right leg
`P (a 1) ⟶ P (b 0)` is a weak equivalence, then `colim (σ ⋙ P) ⟶ colim P` is a
weak equivalence, since `colim P` is the pushout of `colim (σ ⋙ P)` along that
trivial cofibration (`weakEquivalence_colimit_pre_shift`). Iterating, and using
T3 for the tail, `P (a k) ⟶ colim P` is a weak equivalence when all right legs
are weak equivalences and all arrows from level `k` on are
(`weakEquivalence_colimit_ι_of_eventually_constant`). CF6 is not used.

This supports step 3 of the route to P4 in
`docs/mathematics/homotopy-colimits-without-cf6.md` (§6).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Zigzag

/-- The shift on objects. -/
def shiftObj : Zigzag → Zigzag
  | a n => a (n + 1)
  | b n => b (n + 1)

theorem shiftObj_mono : Monotone shiftObj := by
  intro x y h
  change Le x y at h
  cases h with
  | refl => exact le_rfl
  | left n => exact a_le_b (n + 1)
  | right n => exact a_succ_le_b (n + 1)

/-- The shift functor `σ : Z ⥤ Z`. -/
def shift : Zigzag ⥤ Zigzag := shiftObj_mono.functor

@[simp] theorem shift_obj_a (n : ℕ) : shift.obj (a n) = a (n + 1) := rfl

@[simp] theorem shift_obj_b (n : ℕ) : shift.obj (b n) = b (n + 1) := rfl

theorem shiftObj_le_iff {x y : Zigzag} : shiftObj x ≤ shiftObj y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ shiftObj_mono h⟩
  change Le _ _ at h
  cases x <;> cases y <;> simp only [shiftObj] at h <;> cases h
  · exact le_rfl
  · exact a_le_b _
  · exact a_succ_le_b _
  · exact le_rfl

instance : shift.Full where
  map_surjective {_ _} f := ⟨homOfLE (shiftObj_le_iff.1 (leOfHom f)), Subsingleton.elim _ _⟩

instance : shift.Faithful where
  map_injective {_ _} _ _ _ := Subsingleton.elim _ _

theorem shift_injective (x y : Zigzag) (h : shift.obj x = shift.obj y) : x = y := by
  cases x <;> cases y <;> simp_all [shift, shiftObj]

theorem shift_open {z : Zigzag} (x : Zigzag) (f : z ⟶ shift.obj x) : ∃ x', shift.obj x' = z := by
  have h : Le z (shiftObj x) := leOfHom f
  cases x with
  | a n =>
    change Le z (a (n + 1)) at h
    generalize hy : a (n + 1) = y at h
    cases h with
    | refl => exact ⟨a n, hy⟩
    | left => cases hy
    | right => cases hy
  | b n =>
    change Le z (b (n + 1)) at h
    generalize hy : b (n + 1) = y at h
    cases h with
    | refl => exact ⟨b n, hy⟩
    | left m => cases hy; exact ⟨a n, rfl⟩
    | right m => cases hy; exact ⟨a (n + 1), rfl⟩

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- The shift of a Reedy cofibrant zigzag is Reedy cofibrant. -/
theorem isReedyCofibrant_shift (P : Zigzag ⥤ M) [∀ d, HasColimit (latchingDiagram P d)]
    (hP : IsReedyCofibrant P) :
    ∃ (_ : ∀ d, HasColimit (latchingDiagram (shift ⋙ P) d)), IsReedyCofibrant (shift ⋙ P) :=
  OpenEmbedding.isReedyCofibrant shift shift_injective (fun x f ↦ shift_open x f) P hP

/-- In a Reedy cofibrant zigzag, each right leg `P (a (n + 1)) ⟶ P (b n)` is a
cofibration. -/
theorem cofibration_map_a_succ_le_b (P : Zigzag ⥤ M) [∀ d, HasColimit (latchingDiagram P d)]
    (hP : IsReedyCofibrant P) (n : ℕ) : Cofibration (P.map (homOfLE (a_succ_le_b n))) := by
  have hA (m : ℕ) : IsCofibrant (P.obj (a m)) := hP.isCofibrant_obj (a m)
  have hsq := IsPushout.of_is_coproduct' (isColimitLatchingCofan P n) initialIsInitial
  have : Cofibration (initialIsInitial.to ((latchingDiagram P (b n)).obj (latchingLeft n))) := by
    have h : IsCofibrant (P.obj (a n)) := hA n
    rwa [isCofibrant_iff] at h
  have : IsCofibrant ((latchingDiagram P (b n)).obj (latchingRight n)) := hA (n + 1)
  have : Cofibration (colimit.ι (latchingDiagram P (b n)) (latchingRight n)) :=
    cofibration_of_isPushout hsq
  have := (hP (b n)).2
  have hcomp : P.map (homOfLE (a_succ_le_b n)) =
      colimit.ι (latchingDiagram P (b n)) (latchingRight n) ≫ latchingMap P (b n) := by
    rw [ι_latchingMap]
    rfl
  rw [hcomp]
  infer_instance

section OneStep

variable (P : Zigzag ⥤ M) [HasColimit P] [HasColimit (shift ⋙ P)]

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
/-- `colim P` is the pushout of `colim (σ ⋙ P)` along `P (a 1) ⟶ P (b 0)`. -/
noncomputable def isPushoutTailCocone :
    IsColimit (PushoutCocone.mk (W := colimit P) (colimit.ι P (b 0)) (colimit.pre P shift)
      (show P.map (homOfLE (a_succ_le_b 0)) ≫ colimit.ι P (b 0) =
          colimit.ι (shift ⋙ P) (a 0) ≫ colimit.pre P shift by
        rw [colimit.w, colimit.ι_pre]
        rfl)) := by
  refine PushoutCocone.IsColimit.mk _ (fun s ↦ colimit.desc P ⟨s.pt, homMk
      (F := P) (G := (Functor.const Zigzag).obj s.pt)
      (fun n ↦ match n with
        | 0 => P.map (homOfLE (a_le_b 0)) ≫ s.inl
        | n + 1 => colimit.ι (shift ⋙ P) (a n) ≫ s.inr)
      (fun n ↦ match n with
        | 0 => s.inl
        | n + 1 => colimit.ι (shift ⋙ P) (b n) ≫ s.inr)
      (fun n ↦ by
        cases n with
        | zero => simp
        | succ n =>
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
          rw [← Category.assoc]
          exact congrArg (· ≫ s.inr) (colimit.w (shift ⋙ P) (homOfLE (a_le_b n))))
      (fun n ↦ by
        cases n with
        | zero =>
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
          exact s.condition
        | succ n =>
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
          rw [← Category.assoc]
          exact congrArg (· ≫ s.inr) (colimit.w (shift ⋙ P) (homOfLE (a_succ_le_b n))))⟩)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)
  · exact colimit.ι_desc _ _
  · apply colimit.hom_ext
    intro x
    rw [colimit.ι_pre_assoc, colimit.ι_desc]
    cases x <;> rfl
  · apply colimit.hom_ext
    intro x
    rw [colimit.ι_desc]
    cases x with
    | a n =>
      cases n with
      | zero =>
        change colimit.ι P (a 0) ≫ m = P.map (homOfLE (a_le_b 0)) ≫ s.inl
        rw [← h₁, ← Category.assoc, colimit.w]
      | succ n =>
        change colimit.ι P (a (n + 1)) ≫ m = colimit.ι (shift ⋙ P) (a n) ≫ s.inr
        rw [← h₂, colimit.ι_pre_assoc]
        rfl
    | b n =>
      cases n with
      | zero => exact h₁
      | succ n =>
        change colimit.ι P (b (n + 1)) ≫ m = colimit.ι (shift ⋙ P) (b n) ≫ s.inr
        rw [← h₂, colimit.ι_pre_assoc]
        rfl

omit [CategoryWithCofibrations M] [CategoryWithWeakEquivalences M] [HasInitial M]
  [ABCPrecofibrationCategory M] in
theorem isPushout_tail :
    IsPushout (P.map (homOfLE (a_succ_le_b 0))) (colimit.ι (shift ⋙ P) (a 0))
      (colimit.ι P (b 0)) (colimit.pre P shift) :=
  IsPushout.of_isColimit (isPushoutTailCocone P)

end OneStep

/-- **One-step tail lemma.** If the first right leg is a weak equivalence, then the
colimit of the shifted zigzag is weakly equivalent to the colimit. -/
theorem weakEquivalence_colimit_pre_shift (h5 : CoproductCofibrationAxiom.{0} M)
    (P : Zigzag ⥤ M) [∀ d, HasColimit (latchingDiagram P d)] (hP : IsReedyCofibrant P)
    (hr : WeakEquivalence (P.map (homOfLE (a_succ_le_b 0)))) [HasColimit P]
    [HasColimit (shift ⋙ P)] : WeakEquivalence (colimit.pre P shift) := by
  obtain ⟨_, hS⟩ := isReedyCofibrant_shift P hP
  obtain ⟨_, hC⟩ := exists_colimit h5 (shift ⋙ P) hS
  have : IsCofibrant (P.obj (a 1)) := hP.isCofibrant_obj (a 1)
  have := cofibration_map_a_succ_le_b P hP 0
  exact weakEquivalence_of_isPushout (isPushout_tail P)

/-- **T3 for eventually constant zigzags.** Assume T3c. If all right legs of a
Reedy cofibrant zigzag are weak equivalences, and all left legs from level `k` on
are weak equivalences, then `P (a k) ⟶ colim P` is a weak equivalence. -/
theorem weakEquivalence_colimit_ι_of_eventually_constant (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M) (hT : ConstantTelescopeAxiom M) (k : ℕ) :
    ∀ (P : Zigzag ⥤ M) [∀ d, HasColimit (latchingDiagram P d)] (_ : IsReedyCofibrant P)
      (_ : ∀ n, WeakEquivalence (P.map (homOfLE (a_succ_le_b n))))
      (_ : ∀ n, k ≤ n → WeakEquivalence (P.map (homOfLE (a_le_b n)))) [HasColimit P],
      WeakEquivalence (colimit.ι P (a k)) := by
  induction k with
  | zero =>
    intro P _ hP hr hl _
    exact weakEquivalence_colimit_ι_of_homotopicallyConstant h5 h5t hT P hP
      (fun n ↦ hl n (Nat.zero_le n)) hr
  | succ k ih =>
    intro P _ hP hr hl _
    obtain ⟨_, hS⟩ := isReedyCofibrant_shift P hP
    obtain ⟨_, -⟩ := exists_colimit h5 (shift ⋙ P) hS
    have hι := ih (shift ⋙ P) hS (fun n ↦ hr (n + 1)) (fun n hn ↦ hl (n + 1) (by omega))
    have hpre := weakEquivalence_colimit_pre_shift h5 P hP (hr 0)
    have : WeakEquivalence (colimit.ι (shift ⋙ P) (a k) ≫ colimit.pre P shift) := inferInstance
    rw [colimit.ι_pre] at this
    exact this

end Zigzag

end ABCCofibrations
