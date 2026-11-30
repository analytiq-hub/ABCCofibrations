/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ExtensionUpToWeakEquivalence
public import ABCCofibrations.ZigzagChoice
public import ABCCofibrations.ZigzagConstantTelescope
public import ABCCofibrations.SaturatedStructure
public import Mathlib.CategoryTheory.Localization.Composition

/-! # The constant telescope lemma from CF1–CF5

The proof of `docs/mathematics/homotopy-colimits-without-cf6.md`, §6A. Let `P` be a
good cylinder of a cofibrant `A`, `S = tel P` the standard telescope
`A →i₀ P.I ←i₁ A →i₀ P.I ← ⋯` and `∇ : colim S ⟶ A` the fold map. If the weak
equivalences are saturated, `∇` is a weak equivalence (`weakEquivalence_nabla`),
and hence T3c holds (`constantTelescopeAxiom_of_saturated`).

The proof shows `ι₀ ∘ ∇ = 1` in the homotopy category, by a homotopy through a
cylinder of the zigzag `S` built by hand. At `a n` it is a long cylinder
`longCyl P n` of `n + 1` copies of `P.I`, carrying the strict homotopy `K n` from
`ι n` to `ι 0`. At `b n` it is a factorization `E n` of the square boundary `bd P n`.
The boundary loop factors through the next long cylinder (`κ`), so the filler
exists after a trivial cofibration of the target (Lemma E). All fillers are glued
in one target by a single pushout along a coproduct (CF5).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

namespace Zigzag

namespace StandardTelescope

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]
  {A : M} [IsCofibrant A] [HasBinaryCoproduct A A] (P : Cylinder A) [P.IsGood]

/-- The standard telescope of a good cylinder. -/
noncomputable def tel : Zigzag ⥤ M :=
  Zigzag.mk (fun _ ↦ A) (fun _ ↦ P.I) (fun _ ↦ P.i₀) (fun _ ↦ P.i₁)

omit [CategoryWithCofibrations M] [HasInitial M] [ABCPrecofibrationCategory M] [IsCofibrant A]
  [HasBinaryCoproduct A A] [P.IsGood] in
theorem tel_map_left (n : ℕ) : (tel P).map (homOfLE (a_le_b n)) = P.i₀ := mk_map_left _ _ _ _ n

omit [CategoryWithCofibrations M] [HasInitial M] [ABCPrecofibrationCategory M] [IsCofibrant A]
  [HasBinaryCoproduct A A] [P.IsGood] in
theorem tel_map_right (n : ℕ) : (tel P).map (homOfLE (a_succ_le_b n)) = P.i₁ :=
  mk_map_right _ _ _ _ n

instance hasColimit_latching_tel (d : Zigzag) : HasColimit (latchingDiagram (tel P) d) :=
  hasColimit_latching (tel P) (fun _ ↦ (inferInstance : IsCofibrant A)) d

instance : IsCofibrant (A ⨿ A) := coprod_cofibrant

theorem isReedyCofibrant_tel : IsReedyCofibrant (tel P) := by
  apply isReedyCofibrant_of
  · intro n
    exact (inferInstance : IsCofibrant A)
  · intro n
    refine ⟨A ⨿ A, (coprod.inl : A ⟶ A ⨿ A), (coprod.inr : A ⟶ A ⨿ A), coprodIsCoprod A A, P.i,
      ?_, ?_, inferInstance⟩
    · simp [tel, Precylinder.i]
    · simp [tel, Precylinder.i]

section Colimit

variable [HasColimit (tel P)]

/-- The leg at `a n`. -/
noncomputable abbrev ι (n : ℕ) : A ⟶ colimit (tel P) := colimit.ι (tel P) (a n)

/-- The leg at `b n`. -/
noncomputable abbrev c (n : ℕ) : P.I ⟶ colimit (tel P) := colimit.ι (tel P) (b n)

omit [CategoryWithCofibrations M] [HasInitial M] [ABCPrecofibrationCategory M] [IsCofibrant A]
  [HasBinaryCoproduct A A] [P.IsGood] in
@[reassoc]
theorem i₀_c (n : ℕ) : P.i₀ ≫ c P n = ι P n := by
  have h := colimit.w (tel P) (homOfLE (a_le_b n))
  rw [show (tel P).map (homOfLE (a_le_b n)) = P.i₀ by simp [tel]] at h
  exact h

omit [CategoryWithCofibrations M] [HasInitial M] [ABCPrecofibrationCategory M] [IsCofibrant A]
  [HasBinaryCoproduct A A] [P.IsGood] in
@[reassoc]
theorem i₁_c (n : ℕ) : P.i₁ ≫ c P n = ι P (n + 1) := by
  have h := colimit.w (tel P) (homOfLE (a_succ_le_b n))
  rw [show (tel P).map (homOfLE (a_succ_le_b n)) = P.i₁ by simp [tel]] at h
  exact h

/-- The map to the constant diagram. -/
noncomputable def toConst : tel P ⟶ (Functor.const Zigzag).obj A :=
  homMk (fun _ ↦ 𝟙 A) (fun _ ↦ P.π) (fun _ ↦ by simp [tel]) (fun _ ↦ by simp [tel])

/-- The fold map `∇ : colim S ⟶ A`. -/
noncomputable def nabla : colimit (tel P) ⟶ A :=
  colimit.desc (tel P) ⟨A, toConst P⟩

omit [CategoryWithCofibrations M] [HasInitial M] [ABCPrecofibrationCategory M] [IsCofibrant A]
  [HasBinaryCoproduct A A] [P.IsGood] in
@[reassoc (attr := simp)]
theorem ι_nabla (n : ℕ) : ι P n ≫ nabla P = 𝟙 A := by
  simp [nabla, toConst]

omit [CategoryWithCofibrations M] [HasInitial M] [ABCPrecofibrationCategory M] [IsCofibrant A]
  [HasBinaryCoproduct A A] [P.IsGood] in
@[reassoc (attr := simp)]
theorem c_nabla (n : ℕ) : c P n ≫ nabla P = P.π := by
  simp [nabla, toConst]

/-- A long cylinder of `A` with `n + 1` pieces, carrying the homotopy from `ι n`
to `ι 0`: the reversed segments `c (n - 1), …, c 0`, then one constant piece. -/
structure LongCyl (n : ℕ) where
  /-- The object. -/
  obj : M
  /-- The starting end. -/
  start : A ⟶ obj
  /-- The far end. -/
  stop : A ⟶ obj
  /-- The projection to `A`. -/
  q : obj ⟶ A
  /-- The homotopy. -/
  K : obj ⟶ colimit (tel P)
  cofibrant : IsCofibrant obj
  start_q : start ≫ q = 𝟙 A
  stop_q : stop ≫ q = 𝟙 A
  weakEquivalence_q : WeakEquivalence q
  start_K : start ≫ K = ι P n
  stop_K : stop ≫ K = ι P 0

/-- The long cylinders, by recursion: `longCyl (n + 1)` glues a new piece, carrying
`c n`, to the start of `longCyl n`. -/
noncomputable def longCyl : (n : ℕ) → LongCyl P n
  | 0 =>
    { obj := P.I
      start := P.i₀
      stop := P.i₁
      q := P.π
      K := P.π ≫ ι P 0
      cofibrant := cylinder_cofibrant P
      start_q := P.i₀_π
      stop_q := P.i₁_π
      weakEquivalence_q := P.weakEquivalence_π
      start_K := by simp
      stop_K := by simp }
  | n + 1 =>
    haveI := (longCyl n).cofibrant
    haveI := cofibration_cylinder_i₀ P
    haveI := weakEquivalence_cylinder_i₀ P
    haveI := cylinder_cofibrant P
    { obj := pushout P.i₀ (longCyl n).start
      start := P.i₁ ≫ pushout.inl _ _
      stop := (longCyl n).stop ≫ pushout.inr _ _
      q := pushout.desc P.π (longCyl n).q (by rw [P.i₀_π, (longCyl n).start_q])
      K := pushout.desc (c P n) (longCyl n).K (by rw [i₀_c, (longCyl n).start_K])
      cofibrant := by
        have := cofibration_of_isPushout (IsPushout.of_hasPushout P.i₀ (longCyl n).start)
        exact cofibrant_target (pushout.inr P.i₀ (longCyl n).start)
      start_q := by simp
      stop_q := by simp [(longCyl n).stop_q]
      weakEquivalence_q := by
        have := (longCyl n).weakEquivalence_q
        have : WeakEquivalence (pushout.inr P.i₀ (longCyl n).start) :=
          weakEquivalence_of_isPushout (IsPushout.of_hasPushout P.i₀ (longCyl n).start)
        have h : pushout.inr P.i₀ (longCyl n).start ≫
            pushout.desc P.π (longCyl n).q (by rw [P.i₀_π, (longCyl n).start_q]) =
            (longCyl n).q := pushout.inr_desc _ _ _
        have : WeakEquivalence (pushout.inr P.i₀ (longCyl n).start ≫
            pushout.desc P.π (longCyl n).q (by rw [P.i₀_π, (longCyl n).start_q])) := by
          rw [h]
          infer_instance
        exact weakEquivalence_of_precomp (pushout.inr P.i₀ (longCyl n).start) _
      start_K := by simp [i₁_c]
      stop_K := by simp [(longCyl n).stop_K] }

/-- The object of the `n`-th long cylinder. -/
noncomputable abbrev Lo (n : ℕ) : M := (longCyl P n).obj

instance (n : ℕ) : IsCofibrant (Lo P n) := (longCyl P n).cofibrant

instance (n : ℕ) : WeakEquivalence (longCyl P n).q := (longCyl P n).weakEquivalence_q

/-- The new piece of `longCyl (n + 1)`. -/
noncomputable def newPiece (n : ℕ) : P.I ⟶ Lo P (n + 1) :=
  haveI := cofibration_cylinder_i₀ P
  pushout.inl P.i₀ (longCyl P n).start

/-- The inclusion of `longCyl n` into `longCyl (n + 1)`. -/
noncomputable def oldIncl (n : ℕ) : Lo P n ⟶ Lo P (n + 1) :=
  haveI := cofibration_cylinder_i₀ P
  pushout.inr P.i₀ (longCyl P n).start

theorem i₀_newPiece (n : ℕ) : P.i₀ ≫ newPiece P n = (longCyl P n).start ≫ oldIncl P n := by
  have := cofibration_cylinder_i₀ P
  exact pushout.condition

theorem start_succ (n : ℕ) : (longCyl P (n + 1)).start = P.i₁ ≫ newPiece P n := rfl

theorem stop_succ (n : ℕ) : (longCyl P (n + 1)).stop = (longCyl P n).stop ≫ oldIncl P n := rfl

@[reassoc (attr := simp)]
theorem newPiece_q (n : ℕ) : newPiece P n ≫ (longCyl P (n + 1)).q = P.π := by
  have := cofibration_cylinder_i₀ P
  exact pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem oldIncl_q (n : ℕ) : oldIncl P n ≫ (longCyl P (n + 1)).q = (longCyl P n).q := by
  have := cofibration_cylinder_i₀ P
  exact pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem newPiece_K (n : ℕ) : newPiece P n ≫ (longCyl P (n + 1)).K = c P n := by
  have := cofibration_cylinder_i₀ P
  exact pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem oldIncl_K (n : ℕ) : oldIncl P n ≫ (longCyl P (n + 1)).K = (longCyl P n).K := by
  have := cofibration_cylinder_i₀ P
  exact pushout.inr_desc _ _ _

/-! ### The square boundaries -/

instance (n m : ℕ) : HasBinaryCoproduct (Lo P n) (Lo P m) := hasBinaryCoproduct _ _

instance (n m : ℕ) : IsCofibrant (Lo P n ⨿ Lo P m) := coprod_cofibrant

/-- The bottom corners, in `Lo n ⨿ Lo (n + 1)`. -/
noncomputable def sb (n : ℕ) : A ⨿ A ⟶ Lo P n ⨿ Lo P (n + 1) :=
  coprod.map (longCyl P n).start (longCyl P (n + 1)).start

/-- The square boundary, after gluing the bottom. -/
noncomputable def Q₁ (n : ℕ) : M := pushout P.i (sb P n)

instance (n : ℕ) : IsCofibrant (Q₁ P n) := by
  have := cofibration_of_isPushout (IsPushout.of_hasPushout P.i (sb P n))
  exact cofibrant_target (pushout.inr P.i (sb P n))

/-- The top corners, in `Q₁ n`. -/
noncomputable def st (n : ℕ) : A ⨿ A ⟶ Q₁ P n :=
  coprod.map (longCyl P n).stop (longCyl P (n + 1)).stop ≫ pushout.inr P.i (sb P n)

/-- The square boundary `∂ₙ`: bottom and top are copies of `P.I`, the sides are the
long cylinders at `a n` and `a (n + 1)`. -/
noncomputable def bd (n : ℕ) : M := pushout P.i (st P n)

instance (n : ℕ) : IsCofibrant (bd P n) := by
  have := cofibration_of_isPushout (IsPushout.of_hasPushout P.i (st P n))
  exact cofibrant_target (pushout.inr P.i (st P n))

/-- The left side. -/
noncomputable def left (n : ℕ) : Lo P n ⟶ bd P n :=
  coprod.inl ≫ pushout.inr P.i (sb P n) ≫ pushout.inr P.i (st P n)

/-- The right side. -/
noncomputable def right (n : ℕ) : Lo P (n + 1) ⟶ bd P n :=
  coprod.inr ≫ pushout.inr P.i (sb P n) ≫ pushout.inr P.i (st P n)

/-- The bottom. -/
noncomputable def bot (n : ℕ) : P.I ⟶ bd P n :=
  pushout.inl P.i (sb P n) ≫ pushout.inr P.i (st P n)

/-- The top. -/
noncomputable def top (n : ℕ) : P.I ⟶ bd P n := pushout.inl P.i (st P n)

@[reassoc]
theorem i₀_bot (n : ℕ) : P.i₀ ≫ bot P n = (longCyl P n).start ≫ left P n := by
  have h := congrArg (fun t ↦ coprod.inl ≫ t ≫ pushout.inr P.i (st P n))
    (pushout.condition (f := P.i) (g := sb P n))
  simpa [bot, left, sb, Precylinder.i] using h

@[reassoc]
theorem i₁_bot (n : ℕ) : P.i₁ ≫ bot P n = (longCyl P (n + 1)).start ≫ right P n := by
  have h := congrArg (fun t ↦ coprod.inr ≫ t ≫ pushout.inr P.i (st P n))
    (pushout.condition (f := P.i) (g := sb P n))
  simpa [bot, right, sb, Precylinder.i] using h

@[reassoc]
theorem i₀_top (n : ℕ) : P.i₀ ≫ top P n = (longCyl P n).stop ≫ left P n := by
  have h := congrArg (fun t ↦ coprod.inl ≫ t) (pushout.condition (f := P.i) (g := st P n))
  simpa [top, left, st, Precylinder.i] using h

@[reassoc]
theorem i₁_top (n : ℕ) : P.i₁ ≫ top P n = (longCyl P (n + 1)).stop ≫ right P n := by
  have h := congrArg (fun t ↦ coprod.inr ≫ t) (pushout.condition (f := P.i) (g := st P n))
  simpa [top, right, st, Precylinder.i] using h

section Desc

variable {n : ℕ} {X : M} (l : Lo P n ⟶ X) (r : Lo P (n + 1) ⟶ X) (bo tp : P.I ⟶ X)
  (h₁ : P.i₀ ≫ bo = (longCyl P n).start ≫ l) (h₂ : P.i₁ ≫ bo = (longCyl P (n + 1)).start ≫ r)
  (h₃ : P.i₀ ≫ tp = (longCyl P n).stop ≫ l) (h₄ : P.i₁ ≫ tp = (longCyl P (n + 1)).stop ≫ r)

/-- Maps out of the square boundary. -/
noncomputable def bdDesc : bd P n ⟶ X :=
  pushout.desc tp (pushout.desc bo (coprod.desc l r) (by
    ext <;> simp [sb, Precylinder.i, h₁, h₂])) (by
    ext <;> simp [st, Precylinder.i, h₃, h₄])

include h₁ h₂ h₃ h₄

@[reassoc (attr := simp)]
theorem left_bdDesc : left P n ≫ bdDesc P l r bo tp h₁ h₂ h₃ h₄ = l := by
  simp [left, bdDesc]

@[reassoc (attr := simp)]
theorem right_bdDesc : right P n ≫ bdDesc P l r bo tp h₁ h₂ h₃ h₄ = r := by
  simp [right, bdDesc]

@[reassoc (attr := simp)]
theorem bot_bdDesc : bot P n ≫ bdDesc P l r bo tp h₁ h₂ h₃ h₄ = bo := by
  simp [bot, bdDesc]

@[reassoc (attr := simp)]
theorem top_bdDesc : top P n ≫ bdDesc P l r bo tp h₁ h₂ h₃ h₄ = tp := by
  simp [top, bdDesc]

end Desc

theorem bd_hom_ext {n : ℕ} {X : M} {f g : bd P n ⟶ X} (hl : left P n ≫ f = left P n ≫ g)
    (hr : right P n ≫ f = right P n ≫ g) (hb : bot P n ≫ f = bot P n ≫ g)
    (ht : top P n ≫ f = top P n ≫ g) : f = g := by
  apply pushout.hom_ext ht
  apply pushout.hom_ext
  · simpa [bot] using hb
  · apply coprod.hom_ext
    · simpa [left] using hl
    · simpa [right] using hr

/-- The latching map `λ : ∂ₙ ⟶ P.I` of the cylinder zigzag. -/
noncomputable def lam (n : ℕ) : bd P n ⟶ P.I :=
  bdDesc P ((longCyl P n).q ≫ P.i₀) ((longCyl P (n + 1)).q ≫ P.i₁) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Category.assoc, (longCyl P n).start_q, Category.id_comp])
    (by rw [Category.comp_id, ← Category.assoc, (longCyl P (n + 1)).start_q, Category.id_comp])
    (by rw [Category.comp_id, ← Category.assoc, (longCyl P n).stop_q, Category.id_comp])
    (by rw [Category.comp_id, ← Category.assoc, (longCyl P (n + 1)).stop_q, Category.id_comp])

/-- The folding map `κ : ∂ₙ ⟶ longCyl (n + 1)`. -/
noncomputable def kappa (n : ℕ) : bd P n ⟶ Lo P (n + 1) :=
  bdDesc P (oldIncl P n) (𝟙 _) (newPiece P n) (P.π ≫ (longCyl P (n + 1)).stop)
    (i₀_newPiece P n) (by rw [start_succ, Category.comp_id])
    (by simp [stop_succ]) (by simp)

theorem lam_π (n : ℕ) : lam P n ≫ P.π = kappa P n ≫ (longCyl P (n + 1)).q := by
  apply bd_hom_ext <;> simp [lam, kappa, (longCyl P (n + 1)).stop_q]

/-! ### The cylinder of the zigzag -/

theorem exists_fac (n : ℕ) : ∃ (E : M) (j : bd P n ⟶ E) (ε : E ⟶ P.I),
    Cofibration j ∧ WeakEquivalence ε ∧ j ≫ ε = lam P n :=
  factorization (lam P n)

/-- The cylinder of the zigzag at `b n`: a factorization of `λ`. -/
noncomputable def E (n : ℕ) : M := (exists_fac P n).choose

/-- The cofibration `∂ₙ ⟶ E n`. -/
noncomputable def jj (n : ℕ) : bd P n ⟶ E P n := (exists_fac P n).choose_spec.choose

/-- The weak equivalence `E n ⟶ P.I`. -/
noncomputable def εε (n : ℕ) : E P n ⟶ P.I := (exists_fac P n).choose_spec.choose_spec.choose

instance (n : ℕ) : Cofibration (jj P n) := (exists_fac P n).choose_spec.choose_spec.choose_spec.1

instance (n : ℕ) : WeakEquivalence (εε P n) :=
  (exists_fac P n).choose_spec.choose_spec.choose_spec.2.1

@[reassoc (attr := simp)]
theorem jj_εε (n : ℕ) : jj P n ≫ εε P n = lam P n :=
  (exists_fac P n).choose_spec.choose_spec.choose_spec.2.2

instance (n : ℕ) : IsCofibrant (E P n) := cofibrant_target (jj P n)

/-- The cylinder of the zigzag `S`. -/
noncomputable def cylTel : Zigzag ⥤ M :=
  Zigzag.mk (fun n ↦ Lo P n) (fun n ↦ E P n) (fun n ↦ left P n ≫ jj P n)
    (fun n ↦ right P n ≫ jj P n)

theorem cylTel_map_left (n : ℕ) :
    (cylTel P).map (homOfLE (a_le_b n)) = left P n ≫ jj P n := mk_map_left _ _ _ _ n

theorem cylTel_map_right (n : ℕ) :
    (cylTel P).map (homOfLE (a_succ_le_b n)) = right P n ≫ jj P n := mk_map_right _ _ _ _ n

instance hasColimit_latching_cylTel (d : Zigzag) : HasColimit (latchingDiagram (cylTel P) d) :=
  hasColimit_latching (cylTel P) (fun n ↦ (inferInstance : IsCofibrant (Lo P n))) d

theorem isReedyCofibrant_cylTel : IsReedyCofibrant (cylTel P) := by
  apply isReedyCofibrant_of
  · intro n
    exact (inferInstance : IsCofibrant (Lo P n))
  · intro n
    have := cofibration_of_isPushout (IsPushout.of_hasPushout P.i (sb P n))
    have := cofibration_of_isPushout (IsPushout.of_hasPushout P.i (st P n))
    refine ⟨Lo P n ⨿ Lo P (n + 1), (coprod.inl : Lo P n ⟶ _), (coprod.inr : Lo P (n + 1) ⟶ _),
      coprodIsCoprod (Lo P n) (Lo P (n + 1)),
      pushout.inr P.i (sb P n) ≫ pushout.inr P.i (st P n) ≫ jj P n, ?_, ?_, inferInstance⟩
    · simp [cylTel, left]
    · simp [cylTel, right]

/-- The first end `S ⟶ Cyl S`. -/
noncomputable def e₀ : tel P ⟶ cylTel P :=
  homMk (fun n ↦ (longCyl P n).start) (fun n ↦ bot P n ≫ jj P n)
    (fun n ↦ by rw [tel_map_left, cylTel_map_left]; exact i₀_bot_assoc P n (jj P n))
    (fun n ↦ by rw [tel_map_right, cylTel_map_right]; exact i₁_bot_assoc P n (jj P n))

/-- The second end `S ⟶ Cyl S`. -/
noncomputable def e₁ : tel P ⟶ cylTel P :=
  homMk (fun n ↦ (longCyl P n).stop) (fun n ↦ top P n ≫ jj P n)
    (fun n ↦ by rw [tel_map_left, cylTel_map_left]; exact i₀_top_assoc P n (jj P n))
    (fun n ↦ by rw [tel_map_right, cylTel_map_right]; exact i₁_top_assoc P n (jj P n))

/-- The projection `Cyl S ⟶ S`, a levelwise weak equivalence. -/
noncomputable def σσ : cylTel P ⟶ tel P :=
  homMk (fun n ↦ (longCyl P n).q) (fun n ↦ εε P n)
    (fun n ↦ by
      rw [tel_map_left, cylTel_map_left, Category.assoc, jj_εε]
      exact left_bdDesc _ _ _ _ _ _ _ _ _)
    (fun n ↦ by
      rw [tel_map_right, cylTel_map_right, Category.assoc, jj_εε]
      exact right_bdDesc _ _ _ _ _ _ _ _ _)

theorem e₀_σσ : e₀ P ≫ σσ P = 𝟙 _ := by
  ext x
  cases x with
  | a n => exact (longCyl P n).start_q
  | b n =>
    change (bot P n ≫ jj P n) ≫ εε P n = 𝟙 P.I
    rw [Category.assoc, jj_εε]
    exact bot_bdDesc _ _ _ _ _ _ _ _ _

theorem e₁_σσ : e₁ P ≫ σσ P = 𝟙 _ := by
  ext x
  cases x with
  | a n => exact (longCyl P n).stop_q
  | b n =>
    change (top P n ≫ jj P n) ≫ εε P n = 𝟙 P.I
    rw [Category.assoc, jj_εε]
    exact top_bdDesc _ _ _ _ _ _ _ _ _

/-! ### The fillers and the main theorem -/

variable (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)

include h5 in
/-- **The filler at `b n`** (Lemma E): the boundary map `κ ≫ K (n + 1)` extends over
`E n` after a trivial cofibration of the target. -/
theorem exists_filler (n : ℕ) :
    ∃ (T' : M) (t : colimit (tel P) ⟶ T') (F : E P n ⟶ T'), Cofibration t ∧
      WeakEquivalence t ∧ jj P n ≫ F = (kappa P n ≫ (longCyl P (n + 1)).K) ≫ t := by
  have : IsCofibrant (colimit (tel P)) :=
    (Zigzag.exists_colimit h5 (tel P) (isReedyCofibrant_tel P)).2
  let L := (weakEquivalences M).Q
  have : IsIso (L.map (longCyl P (n + 1)).q) :=
    Localization.inverts L _ _ (inferInstance : WeakEquivalence (longCyl P (n + 1)).q).mem
  obtain ⟨T', t, F, ht, htw, hF⟩ := exists_extension_of_map_fac L (jj P n)
    (kappa P n ≫ (longCyl P (n + 1)).K)
    (L.map (εε P n ≫ P.π) ≫ inv (L.map (longCyl P (n + 1)).q) ≫ L.map (longCyl P (n + 1)).K)
    (by rw [← Category.assoc, ← Functor.map_comp, jj_εε_assoc, lam_π, Functor.map_comp,
      Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp])
  exact ⟨T', t, F, ht, htw, hF⟩

include h5 h5t in
/-- **`∇` is invertible in the homotopy category.** -/
theorem isIso_map_nabla : IsIso ((weakEquivalences M).Q.map (nabla P)) := by
  let L := (weakEquivalences M).Q
  choose T' t F ht htw hF using fun n ↦ exists_filler P h5 n
  have : IsCofibrant (colimit (tel P)) :=
    (Zigzag.exists_colimit h5 (tel P) (isReedyCofibrant_tel P)).2
  obtain ⟨T'', s, u, hs, hsu⟩ := exists_common_target h5 h5t (B := colimit (tel P)) t
  obtain ⟨_, -⟩ := Zigzag.exists_colimit h5 (cylTel P) (isReedyCofibrant_cylTel P)
  obtain ⟨_, _, hσ⟩ := Zigzag.weakEquivalence_colimMap h5 h5t (σσ P) (isReedyCofibrant_cylTel P)
    (isReedyCofibrant_tel P) (fun d ↦ by
      cases d with
      | a n => exact (inferInstance : WeakEquivalence (longCyl P n).q)
      | b n => exact (inferInstance : WeakEquivalence (εε P n)))
  -- The four faces of the filler, after gluing.
  have hl' (n : ℕ) : left P n ≫ jj P n ≫ F n ≫ u n = (longCyl P n).K ≫ s := by
    rw [reassoc_of% (hF n), hsu, kappa, left_bdDesc_assoc, oldIncl_K_assoc]
  have hr' (n : ℕ) : right P n ≫ jj P n ≫ F n ≫ u n = (longCyl P (n + 1)).K ≫ s := by
    rw [reassoc_of% (hF n), hsu, kappa, right_bdDesc_assoc, Category.id_comp]
  have hb' (n : ℕ) : bot P n ≫ jj P n ≫ F n ≫ u n = c P n ≫ s := by
    rw [reassoc_of% (hF n), hsu, kappa, bot_bdDesc_assoc, newPiece_K_assoc]
  have ht' (n : ℕ) : top P n ≫ jj P n ≫ F n ≫ u n = P.π ≫ ι P 0 ≫ s := by
    rw [reassoc_of% (hF n), hsu, kappa, top_bdDesc_assoc, Category.assoc,
      reassoc_of% (longCyl P (n + 1)).stop_K]
  -- The homotopy.
  let H : colimit (cylTel P) ⟶ T'' := colimit.desc (cylTel P) ⟨T'', homMk
    (fun n ↦ (longCyl P n).K ≫ s) (fun n ↦ F n ≫ u n)
    (fun n ↦ by
      rw [cylTel_map_left]
      simp only [Category.assoc, Functor.const_obj_map]
      exact (hl' n).trans (congrArg ((longCyl P n).K ≫ ·) (Category.comp_id s).symm))
    (fun n ↦ by
      rw [cylTel_map_right]
      simp only [Category.assoc, Functor.const_obj_map]
      exact (hr' n).trans
        (congrArg ((longCyl P (n + 1)).K ≫ ·) (Category.comp_id s).symm))⟩
  have h₀ : colimMap (e₀ P) ≫ H = s := by
    apply colimit.hom_ext
    intro x
    cases x with
    | a n =>
      simp only [H, e₀, ι_colimMap_assoc, colimit.ι_desc, homMk_app_a]
      rw [← Category.assoc, (longCyl P n).start_K]
    | b n =>
      simp only [H, e₀, ι_colimMap_assoc, colimit.ι_desc, homMk_app_b, Category.assoc]
      exact hb' n
  have h₁ : colimMap (e₁ P) ≫ H = nabla P ≫ ι P 0 ≫ s := by
    apply colimit.hom_ext
    intro x
    cases x with
    | a n =>
      simp only [H, e₁, ι_colimMap_assoc, colimit.ι_desc, homMk_app_a]
      rw [← Category.assoc, (longCyl P n).stop_K]
      exact (ι_nabla_assoc P n (ι P 0 ≫ s)).symm
    | b n =>
      simp only [H, e₁, ι_colimMap_assoc, colimit.ι_desc, homMk_app_b, Category.assoc]
      rw [ht' n]
      exact (c_nabla_assoc P n (ι P 0 ≫ s)).symm
  have hc₀ : colimMap (e₀ P) ≫ colimMap (σσ P) = 𝟙 _ := by
    ext x
    simp only [ι_colimMap_assoc, ι_colimMap, ← NatTrans.comp_app_assoc, e₀_σσ, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
  have hc₁ : colimMap (e₁ P) ≫ colimMap (σσ P) = 𝟙 _ := by
    ext x
    simp only [ι_colimMap_assoc, ι_colimMap, ← NatTrans.comp_app_assoc, e₁_σσ, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
  have : IsIso (L.map (colimMap (σσ P))) := Localization.inverts L _ _ hσ.mem
  have : IsIso (L.map s) := Localization.inverts L _ _ hs.mem
  have he : L.map (colimMap (e₀ P)) = L.map (colimMap (e₁ P)) := by
    rw [← cancel_mono (L.map (colimMap (σσ P))), ← L.map_comp, ← L.map_comp, hc₀, hc₁]
  have hn : L.map (nabla P ≫ ι P 0) = 𝟙 _ := by
    rw [← cancel_mono (L.map s), Category.id_comp, ← L.map_comp, Category.assoc, ← h₁,
      L.map_comp, ← he, ← L.map_comp, h₀]
  refine ⟨L.map (ι P 0), ?_, ?_⟩
  · rw [← L.map_comp, hn]
  · rw [← L.map_comp, ι_nabla, L.map_id]

end Colimit

end StandardTelescope

section Axiom

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]
  (h5 : CoproductCofibrationAxiom.{0} M) (h5t : TrivialCoproductAxiom.{0} M)
  (hsat : ∀ {X Y : M} (f : X ⟶ Y), IsIso ((weakEquivalences M).Q.map f) → WeakEquivalence f)

open StandardTelescope

include h5 h5t hsat in
/-- **The standard telescope.** With saturated weak equivalences, the fold map of the
standard telescope of a good cylinder is a weak equivalence. -/
theorem weakEquivalence_nabla {A : M} [IsCofibrant A] [HasBinaryCoproduct A A]
    (P : Cylinder A) [P.IsGood] [HasColimit (tel P)] : WeakEquivalence (nabla P) :=
  hsat _ (isIso_map_nabla P h5 h5t)

include h5 h5t hsat in
/-- **T3c from CF1–CF5.** In a precofibration category with CF5 whose weak
equivalences are saturated, the constant telescope lemma holds. CF6 is not used. -/
theorem constantTelescopeAxiom_of_saturated : ConstantTelescopeAxiom M := by
  intro A X _ _ r hX hr
  have : IsCofibrant (X.obj (a 0)) := hX.isCofibrant_obj (a 0)
  let := hasBinaryCoproduct (X.obj (a 0)) (X.obj (a 0))
  obtain ⟨P, hP⟩ := exists_good_cylinder (X.obj (a 0))
  have hS := isReedyCofibrant_tel P
  obtain ⟨_, -⟩ := exists_colimit h5 (tel P) hS
  let rS : tel P ⟶ (Functor.const Zigzag).obj A :=
    toConst P ≫ (Functor.const Zigzag).map (r.app (a 0))
  have hr₀ := hr (a 0)
  have hrS (d : Zigzag) : WeakEquivalence (rS.app d) := by
    cases d with
    | a n =>
      change WeakEquivalence (𝟙 _ ≫ r.app (a 0))
      rw [Category.id_comp]
      exact hr₀
    | b n =>
      change WeakEquivalence (P.π ≫ r.app (a 0))
      infer_instance
  obtain ⟨Q, _, t, a₁, a₂, hQ, -, ha₁, ha₂, h₁, h₂⟩ :=
    exists_common_presentation h5 hX hS r rS hr hrS
  obtain ⟨_, -⟩ := exists_colimit h5 Q hQ
  obtain ⟨_, _, hc₁⟩ := weakEquivalence_colimMap h5 h5t a₁ hX hQ ha₁
  obtain ⟨_, _, hc₂⟩ := weakEquivalence_colimMap h5 h5t a₂ hS hQ ha₂
  let dQ := colimit.desc Q ⟨A, t⟩
  have e₁ : colimit.desc X ⟨A, r⟩ = colimMap a₁ ≫ dQ := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc, ι_colimMap_assoc, colimit.ι_desc]
    exact (congr_app h₁ j).symm
  have e₂ : nabla P ≫ r.app (a 0) = colimMap a₂ ≫ dQ := by
    apply colimit.hom_ext
    intro j
    rw [ι_colimMap_assoc, colimit.ι_desc]
    change colimit.ι (tel P) j ≫ colimit.desc (tel P) ⟨_, toConst P⟩ ≫ r.app (a 0) = _
    rw [colimit.ι_desc_assoc]
    exact congr_app h₂.symm j
  have := weakEquivalence_nabla h5 h5t hsat P
  have hdQ : WeakEquivalence dQ := by
    have : WeakEquivalence (colimMap a₂ ≫ dQ) := by
      rw [← e₂]
      infer_instance
    exact weakEquivalence_of_precomp (colimMap a₂) dQ
  rw [e₁]
  infer_instance

end Axiom

end Zigzag

namespace ABCPrecofibrationCategory

section Saturated

variable (C : Type u) [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C] [HasInitial C]

/-- The localization functor of `C`, on the saturated structure. -/
abbrev saturatedQ : Saturated C ⥤ (weakEquivalences C).Localization := (weakEquivalences C).Q

omit [CategoryWithCofibrations C] [HasInitial C] in
/-- The homotopy category of `C` is also a localization at the saturated weak
equivalences. -/
theorem isLocalization_saturation :
    (saturatedQ C).IsLocalization (weakEquivalences (Saturated C)) := by
  let L := saturatedQ C
  let W₁ : MorphismProperty (Saturated C) := weakEquivalences C
  have : L.IsLocalization W₁ :=
    inferInstanceAs ((weakEquivalences C).Q.IsLocalization (weakEquivalences C))
  have : (𝟭 (weakEquivalences C).Localization).IsLocalization ⊥ :=
    Functor.IsLocalization.for_id _ (fun _ _ _ h ↦ h.elim)
  have := CategoryTheory.Functor.IsLocalization.comp L (𝟭 _) W₁ ⊥ (weakEquivalences (Saturated C))
    (fun _ _ _ hf ↦ hf) (fun _ _ f hf ↦ MorphismProperty.Q_inverts _ f hf)
    (fun _ _ _ h ↦ h.elim)
  exact Functor.IsLocalization.of_iso _ (Functor.rightUnitor L)

omit [CategoryWithCofibrations C] [HasInitial C] in
/-- The saturated weak equivalences are saturated: they are detected in the homotopy
category of the saturated structure. -/
theorem weakEquivalence_saturated_of_isIso {X Y : Saturated C} (f : X ⟶ Y)
    (h : IsIso ((weakEquivalences (Saturated C)).Q.map f)) : WeakEquivalence f := by
  have := isLocalization_saturation C
  have h₁ : saturation (Saturated C) f :=
    (saturation_iff (weakEquivalences (Saturated C)).Q f).2 h
  exact ⟨(saturation_iff (saturatedQ C) f).1 h₁⟩

omit [CategoryWithCofibrations C] [HasInitial C] in
/-- The saturated weak equivalences satisfy two out of six. -/
theorem saturated_twoOutOfSix {X₀ X₁ X₂ X₃ : Saturated C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    (h : X₂ ⟶ X₃) (hfg : WeakEquivalence (f ≫ g)) (hgh : WeakEquivalence (g ≫ h)) :
    WeakEquivalence h := by
  let L := (weakEquivalences C).Q
  have h₁ : IsIso (L.map (f ≫ g)) := hfg.mem
  have h₂ : IsIso (L.map (g ≫ h)) := hgh.mem
  rw [L.map_comp] at h₁ h₂
  have : IsSplitEpi (L.map g) :=
    IsSplitEpi.mk' ⟨inv (L.map f ≫ L.map g) ≫ L.map f, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsSplitMono (L.map g) :=
    IsSplitMono.mk' ⟨L.map h ≫ inv (L.map g ≫ L.map h), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : IsIso (L.map g) := isIso_of_epi_of_isSplitMono _
  exact ⟨IsIso.of_isIso_comp_left (L.map g) (L.map h)⟩

variable [ABCPrecofibrationCategory C]

/-- **T3c holds in the saturated structure of any CF1–CF5 category.** CF6 is not
used. -/
theorem constantTelescopeAxiom_saturated (h5 : CoproductCofibrationAxiom.{0} C)
    (h5t : TrivialCoproductAxiom.{0} C) : Zigzag.ConstantTelescopeAxiom (Saturated C) := by
  have := saturated_precofibrationCategory (C := C)
  exact Zigzag.constantTelescopeAxiom_of_saturated
    (saturated_coproductCofibrationAxiom (C := C) h5)
    (saturated_trivialCoproductAxiom (C := C) h5 h5t) (weakEquivalence_saturated_of_isIso C)

end Saturated

end ABCPrecofibrationCategory

end ABCCofibrations
