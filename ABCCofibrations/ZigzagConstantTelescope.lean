/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.Zigzag
public import ABCCofibrations.SequentialColimits
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! # The constant telescope lemma

The constant telescope lemma (T3c of
`docs/mathematics/homotopy-colimits-without-cf6.md`) says that the telescope of a
constant sequence is weakly equivalent to its value. It is the one step of the
CF6-free construction of homotopy colimits that finite manipulations do not
prove. We state it as a hypothesis, `ConstantTelescopeAxiom`, and prove that
CF6 implies it.

In fact CF6 gives the stronger statement for homotopically constant zigzags
(`exists_weakEquivalence_colimit_ι_of_sequential`): for `P : Z ⥤ M` with cofibrant
`P (a n)` and trivial cofibrations `P (a n) ⟶ P (b n)`, the inclusion
`P (a 0) ⟶ colim P` is a weak equivalence. The proof builds the finite
telescopes `C₀ = P (a 0)` and `Cₙ₊₁ = Cₙ ⊔_{P (a n)} P (b n)`, exhibits
`colim P` as their sequential colimit, and applies CF6(2).

Reedy cofibrant zigzags satisfy these hypotheses: `P (a n) ⟶ P (b n)` is the
coproduct inclusion into the latching object, followed by the latching map
(`cofibration_map_a_le_b`).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

namespace Zigzag

/-! ### The latching category of `b n` -/

section Latching

/-- The latching object `a n → b n`. -/
def latchingLeft (n : ℕ) : LatchingCategory (b n) :=
  ⟨Over.mk (homOfLE (a_le_b n)), fun h ↦ Zigzag.noConfusion h⟩

/-- The latching object `a (n + 1) → b n`. -/
def latchingRight (n : ℕ) : LatchingCategory (b n) :=
  ⟨Over.mk (homOfLE (a_succ_le_b n)), fun h ↦ Zigzag.noConfusion h⟩

theorem latching_cases {n : ℕ} (k : LatchingCategory (b n)) :
    k.obj.left = a n ∨ k.obj.left = a (n + 1) := by
  have h : Le k.obj.left (b n) := leOfHom k.obj.hom
  have hne : k.obj.left ≠ b n := k.property
  generalize k.obj.left = x at h hne ⊢
  cases h with
  | refl => exact absurd rfl hne
  | left => exact Or.inl rfl
  | right => exact Or.inr rfl

theorem not_le_a_a {m k : ℕ} (h : m ≠ k) : ¬ a m ≤ a k := by
  intro hle
  change Le _ _ at hle
  cases hle
  exact h rfl

instance {n : ℕ} (k k' : LatchingCategory (b n)) : Subsingleton (k ⟶ k') :=
  ⟨fun _ _ ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Subsingleton.elim _ _))⟩

/-- The two standard latching objects of `b n`. -/
def latchingPair (n : ℕ) : Discrete WalkingPair ⥤ LatchingCategory (b n) :=
  Discrete.functor fun j ↦ match j with
    | .left => latchingLeft n
    | .right => latchingRight n

/-- An isomorphism of latching objects with the same source. -/
def latchingIsoOfEq {n : ℕ} {k k' : LatchingCategory (b n)} (h : k.obj.left = k'.obj.left) :
    k ≅ k' :=
  ObjectProperty.isoMk _ (Over.isoMk (eqToIso h) (Subsingleton.elim _ _))

instance (n : ℕ) : (latchingPair n).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  full := ⟨fun {X Y} f ↦ by
    rcases X with ⟨⟨⟩⟩ <;> rcases Y with ⟨⟨⟩⟩
    · exact ⟨𝟙 _, Subsingleton.elim _ _⟩
    · exact absurd (leOfHom f.hom.left) (not_le_a_a (by omega))
    · exact absurd (leOfHom f.hom.left) (not_le_a_a (by omega))
    · exact ⟨𝟙 _, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun k ↦ by
    rcases latching_cases k with h | h
    · exact ⟨⟨.left⟩, ⟨latchingIsoOfEq (k := latchingLeft n) h.symm⟩⟩
    · exact ⟨⟨.right⟩, ⟨latchingIsoOfEq (k := latchingRight n) h.symm⟩⟩⟩

variable {M : Type u} [Category.{v} M]

/-- The latching object of `b n` is the coproduct of `P (a n)` and `P (a (n + 1))`. -/
noncomputable def isColimitLatchingCofan (P : Zigzag ⥤ M) (n : ℕ)
    [HasColimit (latchingDiagram P (b n))] :
    IsColimit (BinaryCofan.mk (colimit.ι (latchingDiagram P (b n)) (latchingLeft n))
      (colimit.ι (latchingDiagram P (b n)) (latchingRight n))) := by
  let e := (latchingPair n).asEquivalence
  have h := (colimit.isColimit (latchingDiagram P (b n))).whiskerEquivalence e
  refine (IsColimit.equivOfNatIsoOfIso (diagramIsoPair _) _ _ ?_) h
  exact Cocone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩ <;> simp [e, latchingPair])

end Latching

section Cofibrations

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- In a Reedy cofibrant zigzag, each `P (a n) ⟶ P (b n)` is a cofibration. -/
theorem cofibration_map_a_le_b (P : Zigzag ⥤ M) [∀ d, HasColimit (latchingDiagram P d)]
    (hP : IsReedyCofibrant P) (n : ℕ) : Cofibration (P.map (homOfLE (a_le_b n))) := by
  have hA (m : ℕ) : IsCofibrant (P.obj (a m)) := hP.isCofibrant_obj (a m)
  have hsq := (IsPushout.of_is_coproduct' (isColimitLatchingCofan P n) initialIsInitial).flip
  have : IsCofibrant ((latchingDiagram P (b n)).obj (latchingLeft n)) := hA n
  have : Cofibration (initialIsInitial.to ((latchingDiagram P (b n)).obj (latchingRight n))) := by
    have h : IsCofibrant (P.obj (a (n + 1))) := hA (n + 1)
    rwa [isCofibrant_iff] at h
  have : Cofibration (colimit.ι (latchingDiagram P (b n)) (latchingLeft n)) :=
    cofibration_of_isPushout hsq
  have := (hP (b n)).2
  have hcomp : P.map (homOfLE (a_le_b n)) =
      colimit.ι (latchingDiagram P (b n)) (latchingLeft n) ≫ latchingMap P (b n) := by
    rw [ι_latchingMap]
    rfl
  rw [hcomp]
  infer_instance

end Cofibrations

/-! ### Finite telescopes -/

section Stages

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

variable (P : Zigzag ⥤ M) (hA : ∀ n, IsCofibrant (P.obj (a n)))
  (hi : ∀ n, Cofibration (P.map (homOfLE (a_le_b n))))

/-- The `n`-th finite telescope, with the inclusion of `P (a n)`. -/
structure Stage (n : ℕ) where
  /-- The finite telescope `Cₙ`. -/
  obj : M
  /-- The inclusion of the last object `P (a n)`. -/
  j : P.obj (a n) ⟶ obj
  cofibrant : IsCofibrant obj

/-- The finite telescopes `C₀ = P (a 0)` and `Cₙ₊₁ = Cₙ ⊔_{P (a n)} P (b n)`. -/
noncomputable def stage : (n : ℕ) → Stage P n
  | 0 => ⟨P.obj (a 0), 𝟙 _, hA 0⟩
  | n + 1 =>
    letI := (stage n).cofibrant
    letI := hA n
    letI := hi n
    { obj := pushout (P.map (homOfLE (a_le_b n))) (stage n).j
      j := P.map (homOfLE (a_succ_le_b n)) ≫ pushout.inl _ _
      cofibrant := by
        have := cofibration_of_isPushout (IsPushout.of_hasPushout
          (P.map (homOfLE (a_le_b n))) (stage n).j)
        exact cofibrant_target (pushout.inr (P.map (homOfLE (a_le_b n))) (stage n).j) }

instance hasPushout_stage (n : ℕ) :
    HasPushout (P.map (homOfLE (a_le_b n))) (stage P hA hi n).j := by
  have := (stage P hA hi n).cofibrant
  have := hA n
  have := hi n
  infer_instance

variable {P hA hi}

/-- The pushout square defining `Cₙ₊₁`. -/
lemma isPushout_stage (n : ℕ) :
    IsPushout (P.map (homOfLE (a_le_b n))) (stage P hA hi n).j
      (pushout.inl _ _ : _ ⟶ (stage P hA hi (n + 1)).obj)
      (pushout.inr _ _ : _ ⟶ (stage P hA hi (n + 1)).obj) :=
  IsPushout.of_hasPushout _ _

variable (P hA hi)

/-- The inclusion `Cₙ ⟶ Cₙ₊₁`. -/
noncomputable def stageMap (n : ℕ) : (stage P hA hi n).obj ⟶ (stage P hA hi (n + 1)).obj :=
  pushout.inr (P.map (homOfLE (a_le_b n))) (stage P hA hi n).j

/-- The inclusion `P (b n) ⟶ Cₙ₊₁`. -/
noncomputable def stageInl (n : ℕ) : P.obj (b n) ⟶ (stage P hA hi (n + 1)).obj :=
  pushout.inl (P.map (homOfLE (a_le_b n))) (stage P hA hi n).j

lemma stage_succ_j (n : ℕ) :
    (stage P hA hi (n + 1)).j = P.map (homOfLE (a_succ_le_b n)) ≫ stageInl P hA hi n :=
  rfl

@[reassoc]
lemma stage_condition (n : ℕ) :
    P.map (homOfLE (a_le_b n)) ≫ stageInl P hA hi n = (stage P hA hi n).j ≫ stageMap P hA hi n :=
  (isPushout_stage n).w

theorem cofibration_stageMap (n : ℕ) : Cofibration (stageMap P hA hi n) := by
  have := (stage P hA hi n).cofibrant
  have := hA n
  have := hi n
  exact cofibration_of_isPushout (isPushout_stage (hA := hA) (hi := hi) n)

theorem weakEquivalence_stageMap (hw : ∀ n, WeakEquivalence (P.map (homOfLE (a_le_b n))))
    (n : ℕ) : WeakEquivalence (stageMap P hA hi n) := by
  have := (stage P hA hi n).cofibrant
  have := hA n
  have := hi n
  have := hw n
  exact weakEquivalence_of_isPushout (isPushout_stage (hA := hA) (hi := hi) n)

/-- The sequence of finite telescopes. -/
noncomputable def stages : ℕ ⥤ M :=
  Functor.ofSequence (X := fun n ↦ (stage P hA hi n).obj) (stageMap P hA hi)

lemma stages_map_succ (n : ℕ) : (stages P hA hi).map (succHom n) = stageMap P hA hi n :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-! ### The telescope is the sequential colimit of the finite telescopes -/

section Colimit

variable [HasColimit (stages P hA hi)]

/-- The legs of the cocone on `P` with vertex `colim Cₙ`. -/
noncomputable def coconeApp : (x : Zigzag) → P.obj x ⟶ colimit (stages P hA hi)
  | a n => (stage P hA hi n).j ≫ (colimit.ι (stages P hA hi) n : (stage P hA hi n).obj ⟶ _)
  | b n => stageInl P hA hi n ≫
      (colimit.ι (stages P hA hi) (n + 1) : (stage P hA hi (n + 1)).obj ⟶ _)

@[reassoc]
lemma stageMap_ι (n : ℕ) :
    stageMap P hA hi n ≫ colimit.ι (stages P hA hi) (n + 1) = colimit.ι (stages P hA hi) n := by
  rw [← stages_map_succ, colimit.w]

/-- The cocone on `P` with vertex the colimit of the finite telescopes. -/
noncomputable def stagesCocone : Cocone P where
  pt := colimit (stages P hA hi)
  ι :=
    { app := coconeApp P hA hi
      naturality := by
        intro x y f
        have hf := leOfHom f
        change Le x y at hf
        cases hf with
        | refl =>
          obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
          simp
        | left n =>
          obtain rfl : f = homOfLE (a_le_b n) := Subsingleton.elim _ _
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, coconeApp]
          rw [stage_condition_assoc, stageMap_ι]
        | right n =>
          obtain rfl : f = homOfLE (a_succ_le_b n) := Subsingleton.elim _ _
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, coconeApp,
            stage_succ_j, Category.assoc] }

end Colimit

variable {P hA hi}

/-- Maps out of the finite telescopes induced by a cocone on `P`. -/
noncomputable def descStage (s : Cocone P) :
    (n : ℕ) → {u : (stage P hA hi n).obj ⟶ s.pt // (stage P hA hi n).j ≫ u = s.ι.app (a n)}
  | 0 => ⟨s.ι.app (a 0), Category.id_comp _⟩
  | n + 1 =>
    ⟨pushout.desc (s.ι.app (b n)) (descStage s n).1 (by
        rw [(descStage s n).2, s.w]),
      by
        change (P.map (homOfLE (a_succ_le_b n)) ≫ pushout.inl _ _) ≫ _ = _
        rw [Category.assoc, pushout.inl_desc, s.w]⟩

lemma stageInl_descStage (s : Cocone P) (n : ℕ) :
    stageInl P hA hi n ≫ (descStage s (n + 1)).1 = s.ι.app (b n) := by
  exact pushout.inl_desc _ _ _

lemma stageMap_descStage (s : Cocone P) (n : ℕ) :
    stageMap P hA hi n ≫ (descStage s (n + 1)).1 = (descStage s n).1 := by
  exact pushout.inr_desc _ _ _

/-- The cocone on the finite telescopes induced by a cocone on `P`. -/
noncomputable def stagesCoconeOf (s : Cocone P) : Cocone (stages P hA hi) where
  pt := s.pt
  ι := NatTrans.ofSequence (fun n ↦ (descStage s n).1) (fun n ↦ by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
    rw [stages_map_succ, stageMap_descStage])

variable (P hA hi) [HasColimit (stages P hA hi)]

/-- `colim P` is the sequential colimit of the finite telescopes. -/
noncomputable def isColimitStagesCocone : IsColimit (stagesCocone P hA hi) where
  desc s := colimit.desc (stages P hA hi) (stagesCoconeOf s)
  fac s x := by
    cases x with
    | a n =>
      change ((stage P hA hi n).j ≫ colimit.ι (stages P hA hi) n) ≫
        colimit.desc (stages P hA hi) (stagesCoconeOf s) = _
      rw [Category.assoc, colimit.ι_desc]
      exact (descStage s n).2
    | b n =>
      change (stageInl P hA hi n ≫ colimit.ι (stages P hA hi) (n + 1)) ≫
        colimit.desc (stages P hA hi) (stagesCoconeOf s) = _
      rw [Category.assoc, colimit.ι_desc]
      exact stageInl_descStage s n
  uniq s m hm := by
    refine colimit.hom_ext (F := stages P hA hi) fun n ↦ ?_
    rw [colimit.ι_desc]
    change colimit.ι (stages P hA hi) n ≫ m = (descStage s n).1
    induction n with
    | zero =>
      have := hm (a 0)
      change ((𝟙 _) ≫ colimit.ι (stages P hA hi) 0) ≫ m = _ at this
      rw [Category.id_comp] at this
      exact this
    | succ n ih =>
      have := (stage P hA hi n).cofibrant
      have := hA n
      have := hi n
      apply (isPushout_stage (hA := hA) (hi := hi) n).hom_ext
      · change stageInl P hA hi n ≫ _ = stageInl P hA hi n ≫ _
        rw [stageInl_descStage, ← Category.assoc]
        exact hm (b n)
      · change stageMap P hA hi n ≫ _ = stageMap P hA hi n ≫ _
        rw [stageMap_descStage, ← ih, stageMap_ι_assoc]

end Stages

/-! ### CF6 implies the constant telescope lemma -/

section Sequential

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- **CF6 ⇒ T3 for homotopically constant zigzags.** If each `P (a n)` is
cofibrant and each `P (a n) ⟶ P (b n)` is a trivial cofibration, then `colim P`
exists and `P (a 0) ⟶ colim P` is a weak equivalence. -/
theorem exists_weakEquivalence_colimit_ι_of_sequential (h6 : SequentialCofibrationAxiom M)
    (h6t : TrivialSequentialAxiom M) (P : Zigzag ⥤ M) (hA : ∀ n, IsCofibrant (P.obj (a n)))
    (hi : ∀ n, Cofibration (P.map (homOfLE (a_le_b n))))
    (hw : ∀ n, WeakEquivalence (P.map (homOfLE (a_le_b n)))) :
    ∃ _ : HasColimit P, WeakEquivalence (colimit.ι P (a 0)) := by
  have h0 : IsCofibrant ((stages P hA hi).obj 0) := hA 0
  have hs (n : ℕ) : Cofibration ((stages P hA hi).map (succHom n)) := by
    rw [stages_map_succ]
    exact cofibration_stageMap P hA hi n
  have hsw (n : ℕ) : WeakEquivalence ((stages P hA hi).map (succHom n)) := by
    rw [stages_map_succ]
    exact weakEquivalence_stageMap P hA hi hw n
  have := h6.hasColimit _ h0 hs
  let hc := isColimitStagesCocone P hA hi
  have : HasColimit P := ⟨⟨⟨_, hc⟩⟩⟩
  refine ⟨this, ?_⟩
  have hseq : WeakEquivalence (colimit.ι (stages P hA hi) 0) := h6t _ h0 hs hsw
  have hι : colimit.ι P (a 0) ≫ ((colimit.isColimit P).coconePointUniqueUpToIso hc).hom =
      (stagesCocone P hA hi).ι.app (a 0) :=
    (colimit.isColimit P).comp_coconePointUniqueUpToIso_hom hc (a 0)
  have h2 : WeakEquivalence ((stagesCocone P hA hi).ι.app (a 0)) := by
    change WeakEquivalence (𝟙 _ ≫ colimit.ι (stages P hA hi) 0)
    rwa [Category.id_comp]
  have : WeakEquivalence ((colimit.isColimit P).coconePointUniqueUpToIso hc).hom :=
    weakEquivalence_of_isIso _
  rw [← hι] at h2
  replace hseq := h2
  exact (weakEquivalences M).of_postcomp _ _ this.mem hseq.mem |> fun h ↦ ⟨h⟩

end Sequential

/-! ### The hypothesis -/

section Axiom

variable (M : Type u) [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M]

/-- **The constant telescope lemma (T3c)**, as a hypothesis. For a Reedy
cofibrant zigzag `P` with a levelwise weak equivalence `r : P ⟶ const A`, the
induced map `colim P ⟶ A` is a weak equivalence. Equivalently, the telescope of
the constant sequence at `A` is weakly equivalent to `A`. CF6 implies it
(`constantTelescopeAxiom_of_sequential`). CF1–CF5 imply it when the weak equivalences
are saturated (`Zigzag.constantTelescopeAxiom_of_saturated` in
`ConstantTelescopeProof.lean`). -/
def ConstantTelescopeAxiom : Prop :=
  ∀ (A : M) (P : Zigzag ⥤ M) [∀ d, HasColimit (latchingDiagram P d)] [HasColimit P]
    (r : P ⟶ (Functor.const Zigzag).obj A),
    IsReedyCofibrant P → (∀ d, WeakEquivalence (r.app d)) →
      WeakEquivalence (colimit.desc P ⟨A, r⟩)

variable {M} [ABCPrecofibrationCategory M]

open ABCPrecofibrationCategory

/-- CF6 implies the constant telescope lemma. -/
theorem constantTelescopeAxiom_of_sequential (h6 : SequentialCofibrationAxiom M)
    (h6t : TrivialSequentialAxiom M) : ConstantTelescopeAxiom M := by
  intro A P _ _ r hP hr
  have hA (n : ℕ) : IsCofibrant (P.obj (a n)) := hP.isCofibrant_obj (a n)
  have hi (n : ℕ) := cofibration_map_a_le_b P hP n
  have hw (n : ℕ) : WeakEquivalence (P.map (homOfLE (a_le_b n))) := by
    have h := r.naturality (homOfLE (a_le_b n))
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h
    have hb := hr (b n)
    have ha := hr (a n)
    rw [← h] at ha
    exact ⟨(weakEquivalences M).of_postcomp _ _ hb.mem ha.mem⟩
  obtain ⟨_, hι⟩ := exists_weakEquivalence_colimit_ι_of_sequential h6 h6t P hA hi hw
  have hcomp : colimit.ι P (a 0) ≫ colimit.desc P ⟨A, r⟩ = r.app (a 0) := colimit.ι_desc _ _
  have ha0 := hr (a 0)
  rw [← hcomp] at ha0
  exact ⟨(weakEquivalences M).of_precomp _ _ hι.mem ha0.mem⟩

omit [ABCPrecofibrationCategory M] in
/-- In an ABC cofibration category (CF1–CF6), the constant telescope lemma holds. -/
theorem constantTelescopeAxiom [ABCCofibrationCategory M] : ConstantTelescopeAxiom M :=
  constantTelescopeAxiom_of_sequential ABCCofibrationCategory.sequentialCofibrationAxiom
    ABCCofibrationCategory.trivialSequentialAxiom

end Axiom

end Zigzag

end ABCCofibrations
