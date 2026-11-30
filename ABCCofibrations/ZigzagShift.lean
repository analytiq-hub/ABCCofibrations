/-
Copyright (c) 2026 ABCCofibrations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ABCCofibrations contributors
-/
module

public import ABCCofibrations.ZigzagChoice

/-! # The shift lemma for telescopes

Let `Y : ℕ ⥤ M` be a sequence of cofibrant objects, with structure maps
`Φ n : Y n ⟶ Y (n + 1)`. Pulled back along `proj : Z ⥤ ℕ`, the maps `Φ` form a
map of zigzag diagrams `proj ⋙ Y ⟶ proj ⋙ (succ ⋙ Y)`. The **shift lemma**
(`weakEquivalence_colimMap_shift`): every lift of this map to Reedy cofibrant
presentations induces a weak equivalence of telescopes `Tel Y ⟶ Tel (Y[1])`.
Only CF1–CF4 and CF5 are used.

By choice independence (`Lift.weakEquivalence_colimMap_iff`) it suffices to
exhibit one lift whose telescope map is a weak equivalence. We choose
cylinders `Cₙ` for `Φ n` and `Iₙ` for the identity of `Y n`, and set

* `P̃ (a n) = Y n`, `P̃ (b n) = Dₙ = Cₙ ∪_{Y (n+1)} I_{n+1}`, presenting `Y`;
* `R (a n) = Cₙ`, `R (b n) = Eₙ = Cₙ ∪ I_{n+1} ∪ C_{n+1}`, presenting `Y[1]`.

Both are built as pushouts of the cylinder inclusion `Y ⊔ Y ⟶ I_{n+1}` along
maps out of coproducts, so their latching maps are visibly cofibrations. The
map `P̃ ⟶ R` (the left end `Y n ⟶ Cₙ`, and `Dₙ ⟶ Eₙ`) regroups the same pieces,
and its colimit is an isomorphism.

See `docs/mathematics/homotopy-colimits-without-cf6.md` (§3, T2).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace ABCCofibrations

open ABCPrecofibrationCategory

/-- The square `B ⟶ A ⊔ B`, `B ⟶ B'`, `A ⊔ B ⟶ A ⊔ B'`, `B' ⟶ A ⊔ B'` is a pushout. -/
theorem isPushout_coprod_inr_map {C : Type*} [Category C] {A B B' : C} (g : B ⟶ B')
    [HasBinaryCoproduct A B] [HasBinaryCoproduct A B'] :
    IsPushout (coprod.inr : B ⟶ A ⨿ B) g (coprod.map (𝟙 A) g) coprod.inr := by
  refine ⟨⟨by simp⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ coprod.desc (coprod.inl ≫ s.inl) s.inr)
    (fun s ↦ ?_) (fun s ↦ by simp) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · apply coprod.hom_ext
    · simp
    · simpa using s.condition.symm
  · apply coprod.hom_ext
    · simp [← h₁]
    · simpa using h₂

namespace Zigzag

section Sequences

variable {M : Type u} [Category.{v} M] (Y : ℕ ⥤ M)

/-- The structure map `Y n ⟶ Y (n + 1)`. -/
def shiftMap (n : ℕ) : Y.obj n ⟶ Y.obj (n + 1) := Y.map (homOfLE (Nat.le_succ n))

/-- The successor functor `ℕ ⥤ ℕ`. -/
def succFunctor : ℕ ⥤ ℕ := Monotone.functor (f := fun n ↦ n + 1) (by
  intro a b h
  dsimp
  omega)

/-- The structure maps, as a natural transformation `Y ⟶ succ ⋙ Y`. -/
def shiftNat : Y ⟶ succFunctor ⋙ Y where
  app := shiftMap Y
  naturality {i j} g := by
    simp only [Functor.comp_map, shiftMap, ← Y.map_comp]
    rfl

theorem proj_comp_map_left (n : ℕ) :
    (proj ⋙ Y).map (homOfLE (a_le_b n)) = shiftMap Y n := rfl

theorem proj_comp_map_right (n : ℕ) :
    (proj ⋙ Y).map (homOfLE (a_succ_le_b n)) = 𝟙 (Y.obj (n + 1)) := by
  change Y.map (𝟙 (n + 1)) = _
  exact Y.map_id _

theorem proj_succ_map_left (n : ℕ) :
    (proj ⋙ succFunctor ⋙ Y).map (homOfLE (a_le_b n)) = shiftMap Y (n + 1) := rfl

theorem proj_succ_map_right (n : ℕ) :
    (proj ⋙ succFunctor ⋙ Y).map (homOfLE (a_succ_le_b n)) = 𝟙 (Y.obj (n + 1 + 1)) := by
  change Y.map (𝟙 (n + 1 + 1)) = _
  exact Y.map_id _

end Sequences

section Construction

variable {M : Type u} [Category.{v} M] [CategoryWithCofibrations M]
  [CategoryWithWeakEquivalences M] [HasInitial M] [ABCPrecofibrationCategory M]

attribute [local instance] hasBinaryCoproduct coprod_cofibrant cofibration_coprod_inl
  cofibration_coprod_inr

theorem weakEquivalence_id' (X : M) : WeakEquivalence (𝟙 X) := weakEquivalence_of_isIso _

theorem cofibration_id' (X : M) [IsCofibrant X] : Cofibration (𝟙 X) := cofibration_of_isIso _

attribute [local instance] weakEquivalence_id' cofibration_id'

/-- A chosen mapping cylinder: a factorization of `(f, 𝟙) : A ⊔ B ⟶ B` as a
cofibration followed by a weak equivalence. -/
structure MappingCylinder {A B : M} [IsCofibrant A] [IsCofibrant B] (f : A ⟶ B) where
  /-- The cylinder. -/
  obj : M
  /-- The inclusion of both ends. -/
  i : A ⨿ B ⟶ obj
  /-- The projection. -/
  p : obj ⟶ B
  [cof : Cofibration i]
  [we : WeakEquivalence p]
  fac : i ≫ p = coprod.desc f (𝟙 B)

attribute [instance] MappingCylinder.cof MappingCylinder.we

namespace MappingCylinder

variable {A B : M} [IsCofibrant A] [IsCofibrant B] {f : A ⟶ B}

theorem exists_mappingCylinder (f : A ⟶ B) : Nonempty (MappingCylinder f) := by
  obtain ⟨Z, i, p, hi, hp, h⟩ := factorization (coprod.desc f (𝟙 B))
  exact ⟨⟨Z, i, p, h⟩⟩

/-- A choice of mapping cylinder. -/
noncomputable def choice (f : A ⟶ B) : MappingCylinder f :=
  (exists_mappingCylinder f).some

instance (c : MappingCylinder f) : IsCofibrant c.obj := cofibrant_target c.i

/-- The end `A ⟶ Cyl`. -/
noncomputable def left (c : MappingCylinder f) : A ⟶ c.obj := coprod.inl ≫ c.i

/-- The end `B ⟶ Cyl`. -/
noncomputable def right (c : MappingCylinder f) : B ⟶ c.obj := coprod.inr ≫ c.i

@[reassoc (attr := simp)]
theorem left_p (c : MappingCylinder f) : c.left ≫ c.p = f := by
  simp [left, c.fac]

@[reassoc (attr := simp)]
theorem right_p (c : MappingCylinder f) : c.right ≫ c.p = 𝟙 B := by
  simp [right, c.fac]

instance (c : MappingCylinder f) : Cofibration c.left := by
  unfold left
  infer_instance

instance (c : MappingCylinder f) : Cofibration c.right := by
  unfold right
  infer_instance

instance (c : MappingCylinder f) : WeakEquivalence c.right :=
  weakEquivalence_of_postcomp_of_fac (right_p c)

end MappingCylinder

variable (Y : ℕ ⥤ M) [∀ n, IsCofibrant (Y.obj n)]


namespace Shift

/-- The cylinder of `Φ n`. -/
noncomputable def C (n : ℕ) : MappingCylinder (shiftMap Y n) := MappingCylinder.choice _

/-- The cylinder of the identity of `Y n`. -/
noncomputable def I (n : ℕ) : MappingCylinder (𝟙 (Y.obj n)) := MappingCylinder.choice _

/-- `Dₙ = Cₙ ∪_{Y (n+1)} I_{n+1}`, gluing the left end of `I_{n+1}` to the right
end of `Cₙ`; the right end of `I_{n+1}` stays free. -/
noncomputable def D (n : ℕ) : M :=
  pushout (I Y (n + 1)).i (coprod.map (C Y n).right (𝟙 (Y.obj (n + 1))))

/-- `Eₙ = Cₙ ∪ I_{n+1} ∪ C_{n+1}`. -/
noncomputable def E (n : ℕ) : M :=
  pushout (I Y (n + 1)).i (coprod.map (C Y n).right (C Y (n + 1)).left)

noncomputable abbrev inlD (n : ℕ) : (I Y (n + 1)).obj ⟶ D Y n := pushout.inl _ _

noncomputable abbrev inrD (n : ℕ) : (C Y n).obj ⨿ Y.obj (n + 1) ⟶ D Y n := pushout.inr _ _

noncomputable abbrev inlE (n : ℕ) : (I Y (n + 1)).obj ⟶ E Y n := pushout.inl _ _

noncomputable abbrev inrE (n : ℕ) : (C Y n).obj ⨿ (C Y (n + 1)).obj ⟶ E Y n := pushout.inr _ _

instance (n : ℕ) : IsCofibrant (D Y n) := by
  have := cofibration_of_isPushout (IsPushout.of_hasPushout (I Y (n + 1)).i
    (coprod.map (C Y n).right (𝟙 (Y.obj (n + 1)))))
  exact cofibrant_target (inrD Y n)

instance (n : ℕ) : Cofibration (inrD Y n) :=
  cofibration_of_isPushout (IsPushout.of_hasPushout _ _)

instance (n : ℕ) : Cofibration (inrE Y n) :=
  cofibration_of_isPushout (IsPushout.of_hasPushout _ _)

instance (n : ℕ) : IsCofibrant (E Y n) := cofibrant_target (inrE Y n)

instance (n : ℕ) : Cofibration (coprod.map (C Y n).right (𝟙 (Y.obj (n + 1)))) :=
  cofibration_coprod_map _ _

instance (n : ℕ) : WeakEquivalence (coprod.map (C Y n).right (𝟙 (Y.obj (n + 1)))) :=
  weakEquivalence_coprod_map _ _

instance (n : ℕ) : WeakEquivalence (inlD Y n) :=
  weakEquivalence_of_isPushout (IsPushout.of_hasPushout (I Y (n + 1)).i
    (coprod.map (C Y n).right (𝟙 (Y.obj (n + 1))))).flip

/-- The regrouping map `Dₙ ⟶ Eₙ`. -/
noncomputable def ψ (n : ℕ) : D Y n ⟶ E Y n :=
  pushout.desc (inlE Y n) (coprod.map (𝟙 _) (C Y (n + 1)).left ≫ inrE Y n) (by
    rw [pushout.condition, ← Category.assoc, coprod.map_map, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem inlD_ψ (n : ℕ) : inlD Y n ≫ ψ Y n = inlE Y n := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inrD_ψ (n : ℕ) :
    inrD Y n ≫ ψ Y n = coprod.map (𝟙 _) (C Y (n + 1)).left ≫ inrE Y n :=
  pushout.inr_desc _ _ _

@[reassoc]
theorem inr_inrD (n : ℕ) :
    (coprod.inr : Y.obj (n + 1) ⟶ _) ≫ inrD Y n = (I Y (n + 1)).right ≫ inlD Y n := by
  simp only [MappingCylinder.right, Category.assoc, inlD, inrD, pushout.condition,
    coprod.inr_map_assoc, Category.id_comp]

instance (n : ℕ) : Cofibration ((coprod.inr : Y.obj (n + 1) ⟶ _) ≫ inrD Y n) := by
  infer_instance

instance (n : ℕ) : WeakEquivalence ((coprod.inr : Y.obj (n + 1) ⟶ _) ≫ inrD Y n) := by
  rw [inr_inrD]
  infer_instance

/-- `Eₙ` is also the pushout of `Dₙ` and `C_{n+1}` along the free end `Y (n + 1)`. -/
theorem isPushout_E (n : ℕ) :
    IsPushout ((coprod.inr : Y.obj (n + 1) ⟶ _) ≫ inrD Y n) (C Y (n + 1)).left (ψ Y n)
      (coprod.inr ≫ inrE Y n) := by
  have hbig : IsPushout (I Y (n + 1)).i
      (coprod.map (C Y n).right (𝟙 (Y.obj (n + 1))) ≫ coprod.map (𝟙 _) (C Y (n + 1)).left)
      (inlD Y n ≫ ψ Y n) (inrE Y n) := by
    rw [coprod.map_map, Category.comp_id, Category.id_comp, inlD_ψ]
    exact IsPushout.of_hasPushout _ _
  have hbot := IsPushout.of_top hbig (inrD_ψ Y n) (IsPushout.of_hasPushout _ _)
  exact (isPushout_coprod_inr_map (C Y (n + 1)).left).paste_horiz hbot

instance (n : ℕ) : WeakEquivalence ((coprod.inr : (C Y (n + 1)).obj ⟶ _) ≫ inrE Y n) :=
  weakEquivalence_of_isPushout (isPushout_E Y n)

/-- The presentation `P̃` of `Y`. -/
noncomputable def Ptilde : Zigzag ⥤ M :=
  mk (fun n ↦ Y.obj n) (D Y) (fun n ↦ (C Y n).left ≫ coprod.inl ≫ inrD Y n)
    (fun n ↦ coprod.inr ≫ inrD Y n)

/-- The regrouped presentation `R` of `Y[1]`. -/
noncomputable def R : Zigzag ⥤ M :=
  mk (fun n ↦ (C Y n).obj) (E Y) (fun n ↦ coprod.inl ≫ inrE Y n) (fun n ↦ coprod.inr ≫ inrE Y n)

theorem Ptilde_map_left (n : ℕ) :
    (Ptilde Y).map (homOfLE (a_le_b n)) = (C Y n).left ≫ coprod.inl ≫ inrD Y n :=
  mk_map_left _ _ _ _ n

theorem Ptilde_map_right (n : ℕ) :
    (Ptilde Y).map (homOfLE (a_succ_le_b n)) = coprod.inr ≫ inrD Y n :=
  mk_map_right _ _ _ _ n

theorem R_map_left (n : ℕ) : (R Y).map (homOfLE (a_le_b n)) = coprod.inl ≫ inrE Y n :=
  mk_map_left _ _ _ _ n

theorem R_map_right (n : ℕ) : (R Y).map (homOfLE (a_succ_le_b n)) = coprod.inr ≫ inrE Y n :=
  mk_map_right _ _ _ _ n

/-- The regrouping map `P̃ ⟶ R`. -/
noncomputable def φ : Ptilde Y ⟶ R Y :=
  homMk (F := Ptilde Y) (G := R Y) (fun n ↦ (C Y n).left) (ψ Y) (fun n ↦ by
    rw [Ptilde_map_left, R_map_left]; simp) (fun n ↦ by rw [Ptilde_map_right, R_map_right]; simp)

/-- The weak equivalence `Dₙ ⟶ Y (n + 1)`. -/
noncomputable def δ (n : ℕ) : D Y n ⟶ Y.obj (n + 1) :=
  pushout.desc (I Y (n + 1)).p (coprod.desc (C Y n).p (𝟙 _)) (by
    rw [(I Y (n + 1)).fac]
    ext <;> simp)

@[reassoc (attr := simp)]
theorem inlD_δ (n : ℕ) : inlD Y n ≫ δ Y n = (I Y (n + 1)).p := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inrD_δ (n : ℕ) : inrD Y n ≫ δ Y n = coprod.desc (C Y n).p (𝟙 _) :=
  pushout.inr_desc _ _ _

instance (n : ℕ) : WeakEquivalence (δ Y n) :=
  weakEquivalence_of_precomp_of_fac (inlD_δ Y n)

/-- The weak equivalence `Eₙ ⟶ Y (n + 2)`. -/
noncomputable def ε (n : ℕ) : E Y n ⟶ Y.obj (n + 1 + 1) :=
  pushout.desc ((I Y (n + 1)).p ≫ shiftMap Y (n + 1))
    (coprod.desc ((C Y n).p ≫ shiftMap Y (n + 1)) (C Y (n + 1)).p) (by
    rw [← Category.assoc, (I Y (n + 1)).fac]
    ext <;> simp)

@[reassoc (attr := simp)]
theorem inlE_ε (n : ℕ) : inlE Y n ≫ ε Y n = (I Y (n + 1)).p ≫ shiftMap Y (n + 1) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inrE_ε (n : ℕ) :
    inrE Y n ≫ ε Y n = coprod.desc ((C Y n).p ≫ shiftMap Y (n + 1)) (C Y (n + 1)).p :=
  pushout.inr_desc _ _ _

instance (n : ℕ) : WeakEquivalence (ε Y n) := by
  refine weakEquivalence_of_precomp_of_fac (f := (coprod.inr : (C Y (n + 1)).obj ⟶ _) ≫ inrE Y n)
    (fg := (C Y (n + 1)).p) ?_
  simp

/-- `P̃` presents `Y`. -/
noncomputable def rP : Ptilde Y ⟶ proj ⋙ Y :=
  homMk (F := Ptilde Y) (G := proj ⋙ Y) (fun n ↦ 𝟙 (Y.obj n)) (δ Y) (fun n ↦ by
    refine Eq.trans ?_ (Category.id_comp _).symm
    rw [proj_comp_map_left, Ptilde_map_left]; simp) (fun n ↦ by
      rw [proj_comp_map_right, Ptilde_map_right]; simp)

/-- `R` presents `Y[1]`. -/
noncomputable def rR : R Y ⟶ proj ⋙ succFunctor ⋙ Y :=
  homMk (F := R Y) (G := proj ⋙ succFunctor ⋙ Y) (fun n ↦ (C Y n).p) (ε Y) (fun n ↦ by
    rw [proj_succ_map_left, R_map_left]; simp) (fun n ↦ by
      rw [proj_succ_map_right, R_map_right]; simp only [Category.assoc, inrE_ε, coprod.inr_desc]
      exact (Category.comp_id _).symm)

theorem comm : φ Y ≫ rR Y = rP Y ≫ Functor.whiskerLeft proj (shiftNat Y) := by
  ext x
  cases x with
  | a n =>
    change (C Y n).left ≫ (C Y n).p = 𝟙 _ ≫ shiftMap Y n
    simp
  | b n =>
    change ψ Y n ≫ ε Y n = δ Y n ≫ shiftMap Y (n + 1)
    apply pushout.hom_ext
    · simp
    · apply coprod.hom_ext <;> simp

instance : ∀ d, HasColimit (latchingDiagram (Ptilde Y) d) :=
  hasColimit_latching _ (fun n ↦ inferInstanceAs (IsCofibrant (Y.obj n)))

instance : ∀ d, HasColimit (latchingDiagram (R Y) d) :=
  hasColimit_latching _ (fun n ↦ inferInstanceAs (IsCofibrant (C Y n).obj))

theorem isReedyCofibrant_Ptilde : IsReedyCofibrant (Ptilde Y) :=
  isReedyCofibrant_of _ (fun n ↦ inferInstanceAs (IsCofibrant (Y.obj n))) (fun n ↦
    ⟨Y.obj n ⨿ Y.obj (n + 1), (coprod.inl : Y.obj n ⟶ Y.obj n ⨿ Y.obj (n + 1)),
      (coprod.inr : Y.obj (n + 1) ⟶ Y.obj n ⨿ Y.obj (n + 1)),
      coprodIsCoprod (Y.obj n) (Y.obj (n + 1)),
      coprod.map (C Y n).left (𝟙 (Y.obj (n + 1))) ≫ inrD Y n, by rw [Ptilde_map_left]; simp,
      by
        rw [Ptilde_map_right]
        exact (coprod.inr_map_assoc (C Y n).left (𝟙 (Y.obj (n + 1))) (inrD Y n)).trans
          (Category.id_comp _), by
        have := cofibration_coprod_map (C Y n).left (𝟙 (Y.obj (n + 1)))
        infer_instance⟩)

theorem isReedyCofibrant_R : IsReedyCofibrant (R Y) :=
  isReedyCofibrant_of _ (fun n ↦ inferInstanceAs (IsCofibrant (C Y n).obj)) (fun n ↦
    ⟨(C Y n).obj ⨿ (C Y (n + 1)).obj,
      (coprod.inl : (C Y n).obj ⟶ (C Y n).obj ⨿ (C Y (n + 1)).obj),
      (coprod.inr : (C Y (n + 1)).obj ⟶ (C Y n).obj ⨿ (C Y (n + 1)).obj),
      coprodIsCoprod (C Y n).obj (C Y (n + 1)).obj,
      inrE Y n,
      by rw [R_map_left], by rw [R_map_right], inferInstance⟩)

/-! ### The regrouping isomorphism -/

variable [HasColimit (Ptilde Y)]

theorem ι_b_right (n : ℕ) :
    ((coprod.inr : Y.obj (n + 1) ⟶ _) ≫ inrD Y n) ≫ colimit.ι (Ptilde Y) (b n) =
      (C Y (n + 1)).left ≫ coprod.inl ≫ inrD Y (n + 1) ≫ colimit.ι (Ptilde Y) (b (n + 1)) := by
  have h₁ := colimit.w (Ptilde Y) (homOfLE (a_succ_le_b n))
  have h₂ := colimit.w (Ptilde Y) (homOfLE (a_le_b (n + 1)))
  rw [Ptilde_map_right] at h₁
  rw [Ptilde_map_left] at h₂
  simp only [Category.assoc] at h₁ h₂ ⊢
  rw [h₁, h₂]

variable [HasColimit (R Y)]

omit [HasColimit (Ptilde Y)] [HasColimit (R Y)] in
@[reassoc]
theorem inl_inrE (n : ℕ) :
    (coprod.inl : (C Y n).obj ⟶ (C Y n).obj ⨿ (C Y (n + 1)).obj) ≫ inrE Y n =
      coprod.inl ≫ inrD Y n ≫ ψ Y n := by
  simp

/-- The legs of the cocone on `R` with vertex `colim P̃`. -/
noncomputable def coconeR : Cocone (R Y) where
  pt := colimit (Ptilde Y)
  ι := homMk (F := R Y) (G := (Functor.const Zigzag).obj (colimit (Ptilde Y)))
    (fun n ↦ (coprod.inl : (C Y n).obj ⟶ (C Y n).obj ⨿ Y.obj (n + 1)) ≫ inrD Y n ≫
      colimit.ι (Ptilde Y) (b n))
    (fun n ↦ (isPushout_E Y n).desc (colimit.ι (Ptilde Y) (b n))
      ((coprod.inl : (C Y (n + 1)).obj ⟶ (C Y (n + 1)).obj ⨿ Y.obj (n + 1 + 1)) ≫
        inrD Y (n + 1) ≫ colimit.ι (Ptilde Y) (b (n + 1)))
      (ι_b_right Y n))
    (fun n ↦ by
      rw [R_map_left]
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
      erw [Category.assoc, inl_inrE_assoc, (isPushout_E Y n).inl_desc])
    (fun n ↦ by
      rw [R_map_right]
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
      exact (isPushout_E Y n).inr_desc _ _ _)

/-- The inverse of the regrouping map on telescopes. -/
noncomputable def regroupInv : colimit (R Y) ⟶ colimit (Ptilde Y) := colimit.desc (R Y) (coconeR Y)

@[reassoc]
theorem ι_regroupInv (x : Zigzag) :
    colimit.ι (R Y) x ≫ regroupInv Y = (coconeR Y).ι.app x :=
  colimit.ι_desc _ _

theorem colimMap_φ_desc : colimMap (φ Y) ≫ regroupInv Y = 𝟙 (colimit (Ptilde Y)) := by
  apply colimit.hom_ext
  intro x
  cases x with
  | a n =>
    rw [ι_colimMap_assoc, ι_regroupInv, Category.comp_id]
    change (C Y n).left ≫ coprod.inl ≫ inrD Y n ≫ colimit.ι (Ptilde Y) (b n) = _
    have h := colimit.w (Ptilde Y) (homOfLE (a_le_b n))
    rw [Ptilde_map_left] at h
    simpa only [Category.assoc] using h
  | b n =>
    rw [ι_colimMap_assoc, ι_regroupInv, Category.comp_id]
    exact (isPushout_E Y n).inl_desc _ _ _

theorem desc_colimMap_φ : regroupInv Y ≫ colimMap (φ Y) = 𝟙 (colimit (R Y)) := by
  have ha (n : ℕ) : (coconeR Y).ι.app (a n) ≫ colimMap (φ Y) = colimit.ι (R Y) (a n) := by
    change (coprod.inl ≫ inrD Y n ≫ colimit.ι (Ptilde Y) (b n)) ≫ _ = _
    rw [Category.assoc, Category.assoc, ι_colimMap]
    change coprod.inl ≫ inrD Y n ≫ ψ Y n ≫ colimit.ι (R Y) (b n) = _
    have h := colimit.w (R Y) (homOfLE (a_le_b n))
    rw [R_map_left] at h
    simp only [Category.assoc] at h
    rw [inrD_ψ_assoc, coprod.inl_map_assoc, Category.id_comp, h]
  apply colimit.hom_ext
  intro x
  cases x with
  | a n => rw [ι_regroupInv_assoc, Category.comp_id, ha]
  | b n =>
    rw [ι_regroupInv_assoc, Category.comp_id]
    apply (isPushout_E Y n).hom_ext
    · change ψ Y n ≫ (isPushout_E Y n).desc _ _ _ ≫ _ = _
      rw [(isPushout_E Y n).inl_desc_assoc, ι_colimMap]
      rfl
    · change _ ≫ (isPushout_E Y n).desc _ _ _ ≫ _ = _
      rw [(isPushout_E Y n).inr_desc_assoc]
      have h₁ : (coprod.inl : (C Y (n + 1)).obj ⟶ (C Y (n + 1)).obj ⨿ Y.obj (n + 1 + 1)) ≫
          inrD Y (n + 1) ≫ colimit.ι (Ptilde Y) (b (n + 1)) ≫ colimMap (φ Y) =
            colimit.ι (R Y) (a (n + 1)) := by
        rw [← ha (n + 1)]
        change _ = ((coprod.inl : (C Y (n + 1)).obj ⟶ (C Y (n + 1)).obj ⨿ Y.obj (n + 1 + 1)) ≫
          inrD Y (n + 1) ≫ colimit.ι (Ptilde Y) (b (n + 1))) ≫ colimMap (φ Y)
        simp only [Category.assoc]
      have h₂ : (coprod.inr : (C Y (n + 1)).obj ⟶ (C Y n).obj ⨿ (C Y (n + 1)).obj) ≫
          inrE Y n ≫ colimit.ι (R Y) (b n) = colimit.ι (R Y) (a (n + 1)) := by
        have h := colimit.w (R Y) (homOfLE (a_succ_le_b n))
        rw [R_map_right] at h
        simpa only [Category.assoc] using h
      simp only [Category.assoc]
      exact h₁.trans h₂.symm

instance : IsIso (colimMap (φ Y)) :=
  ⟨_, colimMap_φ_desc Y, desc_colimMap_φ Y⟩

end Shift

/-- **The shift lemma.** For a sequence `Y` of cofibrant objects, every lift of
the structure maps `proj ⋙ Y ⟶ proj ⋙ (succ ⋙ Y)` to Reedy cofibrant zigzag
presentations induces a weak equivalence of telescopes. Only CF1–CF4 and CF5
are used. -/
theorem weakEquivalence_colimMap_shift (h5 : CoproductCofibrationAxiom.{0} M)
    (h5t : TrivialCoproductAxiom.{0} M)
    (L : Lift M (Functor.whiskerLeft proj (shiftNat Y))) [HasColimit L.P] [HasColimit L.Q] :
    WeakEquivalence (colimMap L.φ) := by
  let L₀ : Lift M (Functor.whiskerLeft proj (shiftNat Y)) :=
    { P := Shift.Ptilde Y
      Q := Shift.R Y
      reedyP := Shift.isReedyCofibrant_Ptilde Y
      reedyQ := Shift.isReedyCofibrant_R Y
      r := Shift.rP Y
      s := Shift.rR Y
      weq_r := fun x ↦ by
        cases x with
        | a n => exact inferInstanceAs (WeakEquivalence (𝟙 (Y.obj n)))
        | b n => exact inferInstanceAs (WeakEquivalence (Shift.δ Y n))
      weq_s := fun x ↦ by
        cases x with
        | a n => exact inferInstanceAs (WeakEquivalence (Shift.C Y n).p)
        | b n => exact inferInstanceAs (WeakEquivalence (Shift.ε Y n))
      φ := Shift.φ Y
      comm := Shift.comm Y }
  obtain ⟨_, -⟩ := exists_colimit h5 L₀.P L₀.reedyP
  obtain ⟨_, -⟩ := exists_colimit h5 L₀.Q L₀.reedyQ
  rw [Lift.weakEquivalence_colimMap_iff h5 h5t L L₀]
  exact weakEquivalence_of_isIso (colimMap (Shift.φ Y))

end Construction

end Zigzag

end ABCCofibrations
