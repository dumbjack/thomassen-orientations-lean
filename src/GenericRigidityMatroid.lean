import RigidityBase
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Thomassen

/-! ### 1. Open-dense nonvanishing loci of affine-entry determinants -/

theorem continuous_det_of_continuous_entries {E : Type*} [TopologicalSpace E] {m : ℕ}
    (M : E → Matrix (Fin m) (Fin m) ℝ)
    (hcont : ∀ r c : Fin m, Continuous (fun p => M p r c)) :
    Continuous (fun p => (M p).det) := by
  have heq : (fun p => (M p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M p (σ i) i := by
    funext p
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hprod : ∀ σ : Equiv.Perm (Fin m), Continuous (fun x => ∏ i : Fin m, M x (σ i) i) := fun σ => by
    refine Finset.induction_on Finset.univ continuous_const fun a s ha ih => ?_
    simp_rw [Finset.prod_insert ha]
    exact (hcont (σ a) a).mul ih
  refine Finset.induction_on Finset.univ continuous_const fun σ s hσ ih => ?_
  simp_rw [Finset.sum_insert hσ]
  exact (continuous_const.mul (hprod σ)).add ih

theorem exists_poly_det_line {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (M : E → Matrix (Fin m) (Fin m) ℝ)
    (haff : ∀ (r c : Fin m) (p q : E), ∃ a b : ℝ, ∀ t : ℝ, M (p + t • q) r c = a + t * b)
    (p q : E) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, (M (p + t • q)).det = P.eval t := by
  let a : Fin m → Fin m → ℝ := fun r c => (haff r c p q).choose
  let b : Fin m → Fin m → ℝ := fun r c => (haff r c p q).choose_spec.choose
  have hab : ∀ r c t, M (p + t • q) r c = a r c + t * b r c :=
    fun r c => (haff r c p q).choose_spec.choose_spec
  refine ⟨∑ σ : Equiv.Perm (Fin m),
    Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin m, (Polynomial.C (a (σ i) i) + Polynomial.X * Polynomial.C (b (σ i) i)), ?_⟩
  intro t
  rw [Matrix.det_apply, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul, map_prod]
  congr 1
  · simp [Polynomial.coe_evalRingHom]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hab, map_add, map_mul]
    simp [Polynomial.coe_evalRingHom]

theorem dense_open_det_ne_zero {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {m : ℕ}
    (M : E → Matrix (Fin m) (Fin m) ℝ)
    (hcont : ∀ r c : Fin m, Continuous (fun p => M p r c))
    (haff : ∀ (r c : Fin m) (p q : E), ∃ a b : ℝ, ∀ t : ℝ, M (p + t • q) r c = a + t * b)
    (hne : ∃ p₀ : E, (M p₀).det ≠ 0) :
    IsOpen {p : E | (M p).det ≠ 0} ∧ Dense {p : E | (M p).det ≠ 0} := by
  refine ⟨(isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage
    (continuous_det_of_continuous_entries M hcont), ?_⟩
  obtain ⟨p₀, hp₀⟩ := hne
  rw [dense_iff_inter_open]
  intro U hU ⟨p, hpU⟩
  let q : E := p₀ - p
  have hline_cont : Continuous (fun t : ℝ => p + t • q) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre_open : IsOpen {t : ℝ | p + t • q ∈ U} := hU.preimage hline_cont
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | p + t • q ∈ U} := by
    simp only [Set.mem_setOf_eq, zero_smul, add_zero]
    exact hpU
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
  obtain ⟨P, hP⟩ := exists_poly_det_line M haff p q
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hp₀
    have h1 : p + (1 : ℝ) • q = p₀ := by
      rw [one_smul]
      exact add_sub_cancel p p₀
    rw [← h1, hP 1, hP0, Polynomial.eval_zero]
  classical
  let S : Finset ℝ := P.roots.toFinset
  let f : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2)
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ hfn
    dsimp only [f] at hfn
    have h1pos : (0 : ℝ) < (n₁ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n₁]
    have h2pos : (0 : ℝ) < (n₂ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n₂]
    have hmul : δ * ((n₂ : ℝ) + 2) = δ * ((n₁ : ℝ) + 2) :=
      (div_eq_div_iff h1pos.ne' h2pos.ne').mp hfn
    have heq : (n₂ : ℝ) + 2 = (n₁ : ℝ) + 2 := mul_left_cancel₀ hδ_pos.ne' hmul
    exact Nat.cast_injective (R := ℝ) (show (n₁ : ℝ) = (n₂ : ℝ) by linarith)
  have hex : ∃ t ∈ (Finset.range (S.card + 1)).image f, t ∉ S := by
    by_contra hall
    have hsub : (Finset.range (S.card + 1)).image f ⊆ S :=
      fun x hx => by_contra fun hxS => hall ⟨x, hx, hxS⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range] at hcard
    omega
  obtain ⟨t, ht_img, ht_notS⟩ := hex
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht_img
  refine ⟨p + f n • q, ?_, ?_⟩
  · apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hf_pos : 0 < f n := div_pos hδ_pos (by linarith)
    rw [abs_of_pos hf_pos]
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith [mul_lt_mul_of_pos_left hden hδ_pos])
  · change (M (p + f n • q)).det ≠ 0
    rw [hP (f n)]
    intro hroot
    apply ht_notS
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    exact hroot

private lemma dense_inter_of_isOpen {E : Type*} [TopologicalSpace E] {s t : Set E}
    (hso : IsOpen s) (hsd : Dense s) (htd : Dense t) : Dense (s ∩ t) := by
  rw [dense_iff_inter_open] at hsd htd ⊢
  intro u hu hne
  obtain ⟨x, hxu, hxs⟩ := hsd u hu hne
  obtain ⟨y, ⟨hyu, hys⟩, hyt⟩ := htd (u ∩ s) (hu.inter hso) ⟨x, hxu, hxs⟩
  exact ⟨y, hyu, hys, hyt⟩

theorem isOpen_dense_finset_biInter {ι E : Type*} [TopologicalSpace E]
    (Us : Finset ι) (U : ι → Set E)
    (hU : ∀ i ∈ Us, IsOpen (U i) ∧ Dense (U i)) :
    IsOpen (⋂ i ∈ Us, U i) ∧ Dense (⋂ i ∈ Us, U i) := by
  classical
  induction Us using Finset.induction_on with
  | empty =>
    simp [isOpen_univ, dense_univ]
  | @insert a s _ ih =>
    have hEq : (⋂ i ∈ insert a s, U i) = U a ∩ ⋂ i ∈ s, U i := by
      ext x
      simp
    rw [hEq]
    have haU := hU a (Finset.mem_insert_self a s)
    have hsU := ih fun i hi => hU i (Finset.mem_insert_of_mem hi)
    exact ⟨haU.1.inter hsU.1, dense_inter_of_isOpen haU.1 haU.2 hsU.2⟩

theorem exists_mem_finset_inter_open_dense {ι E : Type*} [TopologicalSpace E] [Nonempty E]
    (Us : Finset ι) (U : ι → Set E)
    (hU : ∀ i ∈ Us, IsOpen (U i) ∧ Dense (U i)) :
    (⋂ i ∈ Us, U i).Nonempty := by
  have hd := (isOpen_dense_finset_biInter Us U hU).2
  rw [dense_iff_inter_open] at hd
  simpa using hd Set.univ isOpen_univ Set.univ_nonempty

/-! ### 2. Square-submatrix characterization of linear independence -/

private lemma linearIndependent_insert_of_not_mem_span {α W : Type*} [DecidableEq α]
    [AddCommGroup W] [Module ℝ W] (v : α → W) {I : Finset α} {e : α}
    (hI : LinearIndependent ℝ (fun x : I => v x.1))
    (he : v e ∉ Submodule.span ℝ (Set.range (fun x : I => v x.1))) :
    LinearIndependent ℝ (fun x : (insert e I : Finset α) => v x.1) := by
  have heI : e ∉ I := fun h => he (Submodule.subset_span ⟨⟨e, h⟩, rfl⟩)
  rw [Fintype.linearIndependent_iff] at hI ⊢
  intro g hg
  let c : α → ℝ := fun a => if h : a ∈ insert e I then g ⟨a, h⟩ else 0
  have hsum : ∑ a ∈ insert e I, c a • v a = 0 := by
    rw [← hg]
    refine (Finset.sum_coe_sort (insert e I) (fun a => c a • v a)).symm.trans ?_
    exact Finset.sum_congr rfl fun x _ => by dsimp only [c]; rw [dif_pos x.2]
  rw [Finset.sum_insert heI] at hsum
  have hce : c e = 0 := by
    by_contra hne
    have hve : v e = ∑ x ∈ I, (-(c e)⁻¹ * c x) • v x := by
      have h1 : c e • v e = -∑ x ∈ I, c x • v x := eq_neg_of_add_eq_zero_left hsum
      calc v e = (c e)⁻¹ • (c e • v e) := by rw [inv_smul_smul₀ hne]
        _ = (c e)⁻¹ • (-∑ x ∈ I, c x • v x) := by rw [h1]
        _ = ∑ x ∈ I, (-(c e)⁻¹ * c x) • v x := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [neg_mul, neg_smul, mul_smul]
    apply he
    rw [hve]
    exact Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  rw [hce, zero_smul, zero_add] at hsum
  have hcI : ∀ x : I, c x.1 = 0 :=
    hI (fun x : I => c x.1) ((Finset.sum_coe_sort I (fun a => c a • v a)).trans hsum)
  rintro ⟨a, ha⟩
  have hca : c a = g ⟨a, ha⟩ := dif_pos ha
  rw [← hca]
  rcases Finset.mem_insert.mp ha with rfl | haI
  · exact hce
  · exact hcI ⟨a, haI⟩

private lemma exists_max_linearIndependent_subset {α W : Type*} [Fintype α]
    [AddCommGroup W] [Module ℝ W] (v : α → W) :
    ∃ T : Finset α, LinearIndependent ℝ (fun x : T => v x.1) ∧
      Submodule.span ℝ (Set.range (fun x : T => v x.1)) =
        Submodule.span ℝ (Set.range v) := by
  classical
  let C : Finset (Finset α) :=
    (Finset.univ : Finset α).powerset.filter (fun T => LinearIndependent ℝ (fun x : T => v x.1))
  have hC_ne : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    rw [Fintype.linearIndependent_iff]
    rintro _ _ ⟨x, hx⟩
    simp at hx
  obtain ⟨T, hTC, hTmax⟩ := Finset.exists_max_image C Finset.card hC_ne
  have hTind : LinearIndependent ℝ (fun x : T => v x.1) := (Finset.mem_filter.mp hTC).2
  refine ⟨T, hTind, le_antisymm ?_ ?_⟩
  · refine Submodule.span_mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    by_contra hnot
    have haT : a ∉ T := fun h => hnot (Submodule.subset_span ⟨⟨a, h⟩, rfl⟩)
    have hins_ind := linearIndependent_insert_of_not_mem_span v hTind hnot
    have hins_C : insert a T ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins_ind⟩
    have hle := hTmax (insert a T) hins_C
    have hcard : (insert a T).card = T.card + 1 := by simp [haT]
    omega

theorem linearIndependent_iff_exists_det_ne_zero {m : ℕ} {β : Type*} [Fintype β]
    (A : Matrix (Fin m) β ℝ) :
    LinearIndependent ℝ (fun r : Fin m => fun c : β => A r c) ↔
      ∃ col : Fin m → β, (Matrix.of fun r c : Fin m => A r (col c)).det ≠ 0 := by
  constructor
  · intro hrows
    let cols : β → (Fin m → ℝ) := fun c r => A r c
    have hinj : Function.Injective A.transpose.mulVecLin := by
      intro w₁ w₂ hw
      have hdiff : A.transpose.mulVecLin (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
      rw [Fintype.linearIndependent_iff] at hrows
      have h0 : ∀ r : Fin m, (w₁ - w₂) r = 0 := by
        refine hrows (w₁ - w₂) ?_
        funext c
        have hwc := congrFun hdiff c
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.row_apply,
          Matrix.transpose_apply, Pi.zero_apply] at hwc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hwc]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      funext r
      exact sub_eq_zero.mp (h0 r)
    have hrankT : A.transpose.rank = m := by
      change Module.finrank ℝ (LinearMap.range A.transpose.mulVecLin) = m
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hrank : A.rank = m := by
      rw [← Matrix.rank_transpose A]
      exact hrankT
    have hrange : LinearMap.range A.mulVecLin = Submodule.span ℝ (Set.range cols) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        have hy : A.mulVecLin x = ∑ c : β, x c • cols c := by
          funext r
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.row_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols]
          exact Finset.sum_congr rfl fun c _ => mul_comm _ _
        rw [hy]
        exact Submodule.sum_mem _ fun c _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        classical
        refine ⟨Pi.single c (1 : ℝ), ?_⟩
        funext r
        simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, cols]
    obtain ⟨T, hTind, hTspan⟩ := exists_max_linearIndependent_subset cols
    have hTcard : T.card = m := by
      have h1 := finrank_span_eq_card hTind
      rw [Fintype.card_coe] at h1
      rw [← h1, hTspan, ← hrange]
      exact hrank
    let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
    let col : Fin m → β := fun j => (e j).1
    refine ⟨col, ?_⟩
    have hcol_ind : LinearIndependent ℝ (fun j : Fin m => cols (col j)) :=
      hTind.comp e e.injective
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Matrix.det_isEmpty]
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let b : Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hcol_ind
        (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r j => A r (col j)
    let C : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun r k => b.equivFun (Pi.single k (1 : ℝ)) r
    have hCB : C * B = 1 := by
      ext r j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, C, B]
      have hdecomp : ∑ k : Fin m, A k (col j) • Pi.single k (1 : ℝ) = cols (col j) := by
        funext i
        simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, cols]
      have hmap := congrArg b.equivFun hdecomp
      rw [map_sum] at hmap
      have hmap_r := congrFun hmap r
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hmap_r
      have hbj : b.equivFun (cols (col j)) r = if r = j then 1 else 0 := by
        have hb0 : b j = cols (col j) := by simp [b]
        rw [← hb0, b.equivFun_apply, b.repr_self, Finsupp.single_apply]
        simp only [eq_comm]
      rw [hbj] at hmap_r
      exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans hmap_r
    intro hB0
    have h1 := congrArg Matrix.det hCB
    rw [Matrix.det_mul, Matrix.det_one, hB0, mul_zero] at h1
    exact zero_ne_one h1
  · rintro ⟨col, hdet⟩
    rw [Fintype.linearIndependent_iff]
    intro w hw
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r c => A r (col c)
    have hwB : Matrix.vecMul w B = 0 := by
      funext c
      have hwc := congrFun hw (col c)
      simpa [Matrix.vecMul, dotProduct, B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hwc
    have hinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet)
    have hw0 : w = 0 := by
      calc w = Matrix.vecMul w (1 : Matrix (Fin m) (Fin m) ℝ) := (Matrix.vecMul_one w).symm
        _ = Matrix.vecMul w (B * B⁻¹) := by rw [hinv]
        _ = Matrix.vecMul (Matrix.vecMul w B) B⁻¹ := (Matrix.vecMul_vecMul w B B⁻¹).symm
        _ = 0 := by rw [hwB, Matrix.zero_vecMul]
    intro r
    exact congrFun hw0 r

/-! ### 3. Open-dense loci for rigidity independence and general position -/

private lemma isOpen_dense_linearIndependent_rows {V β : Type*} [Fintype β] {d m : ℕ}
    (A : (V → Fin d → ℝ) → Matrix (Fin m) β ℝ)
    (hcont : ∀ (r : Fin m) (c : β), Continuous (fun p => A p r c))
    (haff : ∀ (r : Fin m) (c : β) (p q : V → Fin d → ℝ),
      ∃ a b : ℝ, ∀ t : ℝ, A (p + t • q) r c = a + t * b)
    (hne : ∃ p₀ : V → Fin d → ℝ,
      LinearIndependent ℝ (fun r : Fin m => fun c : β => A p₀ r c)) :
    IsOpen {p : V → Fin d → ℝ | LinearIndependent ℝ (fun r : Fin m => fun c : β => A p r c)} ∧
    Dense {p : V → Fin d → ℝ | LinearIndependent ℝ (fun r : Fin m => fun c : β => A p r c)} := by
  let S : Set (V → Fin d → ℝ) :=
    {p | LinearIndependent ℝ (fun r : Fin m => fun c : β => A p r c)}
  let U : (Fin m → β) → Set (V → Fin d → ℝ) :=
    fun col => {p | (Matrix.of fun r c : Fin m => A p r (col c)).det ≠ 0}
  have hU_open : ∀ col : Fin m → β, IsOpen (U col) := fun col =>
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage
      (continuous_det_of_continuous_entries
        (fun p => Matrix.of fun r c : Fin m => A p r (col c))
        (fun r c => hcont r (col c)))
  have hS_eq : S = ⋃ col : Fin m → β, U col := by
    ext p
    simp only [S, U, Set.mem_setOf_eq, Set.mem_iUnion, linearIndependent_iff_exists_det_ne_zero]
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨col₀, hcol₀⟩ := (linearIndependent_iff_exists_det_ne_zero (A p₀)).mp hp₀
  have hU₀_dense : Dense (U col₀) :=
    (dense_open_det_ne_zero
      (fun p => Matrix.of fun r c : Fin m => A p r (col₀ c))
      (fun r c => hcont r (col₀ c))
      (fun r c => haff r (col₀ c))
      ⟨p₀, hcol₀⟩).2
  refine ⟨?_, ?_⟩
  · change IsOpen S
    rw [hS_eq]
    exact isOpen_iUnion hU_open
  · change Dense S
    rw [hS_eq]
    exact hU₀_dense.mono (Set.subset_iUnion U col₀)

private lemma continuous_rigidityRow_entry {V : Type*} [DecidableEq V] {d : ℕ}
    (e : Sym2 V) (xi : V × Fin d) :
    Continuous (fun p : V → Fin d → ℝ => rigidityRow p e xi) := by
  refine Sym2.ind (fun u v => ?_) e
  have hfun : (fun p : V → Fin d → ℝ => rigidityRow p (s(u, v)) xi) =
      fun p => (if xi.1 = u then p u xi.2 - p v xi.2 else 0) +
        (if xi.1 = v then p v xi.2 - p u xi.2 else 0) :=
    funext fun _ => rfl
  have hite : ∀ (P : Prop) (inst : Decidable P) (f : (V → Fin d → ℝ) → ℝ),
      Continuous f → Continuous (fun p => @ite ℝ P inst (f p) 0) := by
    intro P inst f hf
    cases inst with
    | isTrue _ => exact hf
    | isFalse _ => exact continuous_const
  rw [hfun]
  have hcoord : ∀ w : V, Continuous (fun p : V → Fin d → ℝ => p w xi.2) :=
    fun w => (continuous_apply xi.2).comp (continuous_apply w)
  refine Continuous.add ?_ ?_
  · exact hite _ _ (fun p => p u xi.2 - p v xi.2) ((hcoord u).sub (hcoord v))
  · exact hite _ _ (fun p => p v xi.2 - p u xi.2) ((hcoord v).sub (hcoord u))

private lemma affine_rigidityRow_entry {V : Type*} [DecidableEq V] {d : ℕ}
    (e : Sym2 V) (xi : V × Fin d) (p q : V → Fin d → ℝ) :
    ∃ a b : ℝ, ∀ t : ℝ, rigidityRow (p + t • q) e xi = a + t * b := by
  refine Sym2.ind (fun u v => ?_) e
  refine ⟨rigidityRow p (s(u, v)) xi, rigidityRow q (s(u, v)) xi, fun t => ?_⟩
  simp only [rigidityRow, Sym2.lift_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem isOpen_dense_isRigidityIndepAt {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (F : Finset (Sym2 V)) (hF : IsGenericRigidityIndep d F) :
    IsOpen {p : V → Fin d → ℝ | IsRigidityIndepAt p F} ∧
    Dense {p : V → Fin d → ℝ | IsRigidityIndepAt p F} := by
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let A : (V → Fin d → ℝ) → Matrix (Fin F.card) (V × Fin d) ℝ :=
    fun p => Matrix.of fun r xi => rigidityRow p (e r).1 xi
  have hiff : ∀ p : V → Fin d → ℝ,
      IsRigidityIndepAt p F ↔
        LinearIndependent ℝ (fun r : Fin F.card => fun xi : V × Fin d => A p r xi) := by
    intro p
    constructor
    · intro hp
      exact hp.comp e e.injective
    · intro hp
      have hcomp := hp.comp e.symm e.symm.injective
      have heq : (fun x : F => rigidityRow p x.1) = ((fun r xi => A p r xi) ∘ ⇑e.symm) := by
        funext x xi; simp [A]
      rw [IsRigidityIndepAt, heq]
      exact hcomp
  have hset : {p : V → Fin d → ℝ | IsRigidityIndepAt p F} =
      {p : V → Fin d → ℝ |
        LinearIndependent ℝ (fun r : Fin F.card => fun xi : V × Fin d => A p r xi)} := by
    ext p
    exact hiff p
  rw [hset]
  obtain ⟨p₀, hp₀⟩ := hF
  exact isOpen_dense_linearIndependent_rows A
    (fun r xi => continuous_rigidityRow_entry (e r).1 xi)
    (fun r xi => affine_rigidityRow_entry (e r).1 xi)
    ⟨p₀, (hiff p₀).mp hp₀⟩

private lemma affineIndependent_iff_cons_linearIndependent {ι : Type*} [Fintype ι] {d : ℕ}
    (pts : ι → Fin d → ℝ) :
    AffineIndependent ℝ pts ↔
      LinearIndependent ℝ (fun i : ι => Fin.cons (α := fun _ => ℝ) (1 : ℝ) (pts i)) := by
  rw [affineIndependent_iff_of_fintype ℝ, Fintype.linearIndependent_iff]
  constructor
  · intro h w hw
    have hw0 : ∑ i : ι, w i = 0 := by
      have h0 := congrFun hw 0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hws : Finset.univ.weightedVSub pts w = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination _ hw0]
      funext j
      have hj := congrFun hw j.succ
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    exact h w hw0 hws
  · intro h w hw0 hws
    apply h w
    rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hws
    funext k
    refine Fin.cases ?_ ?_ k
    · simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hw0
    · intro j
      have hj := congrFun hws j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj

theorem isOpen_dense_inGeneralPosition {V : Type*} [Fintype V] {d : ℕ}
    (hgp : ∃ p₀ : V → Fin d → ℝ, InGeneralPosition p₀) :
    IsOpen {p : V → Fin d → ℝ | InGeneralPosition p} ∧
    Dense {p : V → Fin d → ℝ | InGeneralPosition p} := by
  obtain ⟨p₀, hp₀⟩ := hgp
  classical
  let smallSets : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter (fun S => S.card ≤ d + 1)
  let U : Finset V → Set (V → Fin d → ℝ) :=
    fun S => {p | AffineIndependent ℝ (fun v : S => p v.1)}
  have hEq : {p : V → Fin d → ℝ | InGeneralPosition p} = ⋂ S ∈ smallSets, U S := by
    ext p
    simp only [Set.mem_setOf_eq, InGeneralPosition, Set.mem_iInter, smallSets,
      Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, U]
  rw [hEq]
  refine isOpen_dense_finset_biInter smallSets U fun S hS => ?_
  have hScard : S.card ≤ d + 1 := (Finset.mem_filter.mp hS).2
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let A : (V → Fin d → ℝ) → Matrix (Fin S.card) (Fin (d + 1)) ℝ :=
    fun p => Matrix.of fun r k => Fin.cons (α := fun _ => ℝ) (1 : ℝ) (p (e r).1) k
  have hiff : ∀ p : V → Fin d → ℝ,
      AffineIndependent ℝ (fun v : S => p v.1) ↔
        LinearIndependent ℝ (fun r : Fin S.card => fun k : Fin (d + 1) => A p r k) := by
    intro p
    rw [affineIndependent_iff_cons_linearIndependent]
    constructor
    · intro hp
      exact hp.comp e e.injective
    · intro hp
      have hcomp := hp.comp e.symm e.symm.injective
      convert hcomp using 1
      funext v k
      simp [A]
  have hUeq : U S =
      {p : V → Fin d → ℝ |
        LinearIndependent ℝ (fun r : Fin S.card => fun k : Fin (d + 1) => A p r k)} := by
    ext p
    exact hiff p
  rw [hUeq]
  refine isOpen_dense_linearIndependent_rows A ?_ ?_ ⟨p₀, (hiff p₀).mp (hp₀ S hScard)⟩
  · intro r k
    refine Fin.cases ?_ ?_ k
    · simpa [A] using (continuous_const : Continuous (fun _ : V → Fin d → ℝ => (1 : ℝ)))
    · intro j
      have h1 : Continuous (fun p : V → Fin d → ℝ => p (e r).1 j) :=
        (continuous_apply j).comp (continuous_apply (e r).1)
      simpa [A] using h1
  · intro r k p q
    refine Fin.cases ?_ ?_ k
    · exact ⟨1, 0, fun t => by simp [A]⟩
    · intro j
      exact ⟨p (e r).1 j, q (e r).1 j, fun t => by simp [A]⟩

theorem exists_inGeneralPosition_momentCurve (V : Type*) [Fintype V] (d : ℕ) :
    ∃ p₀ : V → Fin d → ℝ, InGeneralPosition p₀ := by
  let t : V → ℝ := fun v => ((Fintype.equivFin V v).1 : ℝ)
  have ht_inj : Function.Injective t := fun u v huv => by
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) huv
  let p₀ : V → Fin d → ℝ := fun v j => (t v) ^ (j.1 + 1)
  refine ⟨p₀, fun S hS => ?_⟩
  rw [affineIndependent_iff_of_fintype ℝ]
  intro w hw0 hws
  rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hws
  have hpow : ∀ k : ℕ, k ≤ d → ∑ v : S, w v * (t v.1) ^ k = 0 := by
    intro k hk
    cases k with
    | zero =>
      simpa using hw0
    | succ j =>
      have hj : j < d := Nat.lt_of_succ_le hk
      have hcomp := congrFun hws ⟨j, hj⟩
      simpa [p₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcomp
  intro u
  classical
  let L : Polynomial ℝ :=
    ∏ v ∈ (Finset.univ : Finset S).erase u, (Polynomial.X - Polynomial.C (t v.1))
  have hL_deg : L.natDegree < d + 1 := by
    calc L.natDegree
        ≤ ∑ v ∈ (Finset.univ : Finset S).erase u,
            (Polynomial.X - Polynomial.C (t v.1)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset S).erase u, 1 := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Polynomial.natDegree_X_sub_C]
      _ = ((Finset.univ : Finset S).erase u).card := by simp
      _ < (Finset.univ : Finset S).card := Finset.card_erase_lt_of_mem (Finset.mem_univ u)
      _ = S.card := Fintype.card_coe S
      _ ≤ d + 1 := hS
  have hexpand : ∀ x : ℝ, L.eval x = ∑ k ∈ Finset.range (d + 1), L.coeff k * x ^ k := by
    intro x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      exact Finset.mem_range.mpr
        (lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk))
          hL_deg)
    · intro k _ hk
      have hk0 : L.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
      rw [hk0, zero_mul]
  have hsum_zero : ∑ v : S, w v * L.eval (t v.1) = 0 := by
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc ∑ v : S, w v * (L.coeff k * (t v.1) ^ k)
        = L.coeff k * ∑ v : S, w v * (t v.1) ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := by rw [hpow k hk_le, mul_zero]
  have hsum_single : ∑ v : S, w v * L.eval (t v.1) = w u * L.eval (t u.1) := by
    refine Finset.sum_eq_single u ?_ ?_
    · intro v _ hvu
      have hroot : L.eval (t v.1) = 0 := by
        dsimp only [L]
        rw [← Polynomial.coe_evalRingHom, map_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩) ?_
        simp [Polynomial.coe_evalRingHom]
      rw [hroot, mul_zero]
    · intro hu
      exact (hu (Finset.mem_univ u)).elim
  have hLu_ne : L.eval (t u.1) ≠ 0 := by
    dsimp only [L]
    rw [← Polynomial.coe_evalRingHom, map_prod, Finset.prod_ne_zero_iff]
    intro v hv
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext (ht_inj h)).symm
  rw [hsum_single] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_right hLu_ne

/-! ### 4. Universal Generic Configuration Theorem -/

theorem exists_universal_generic_config (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    ∃ p : V → Fin d → ℝ, InGeneralPosition p ∧
      ∀ F : Finset (Sym2 V), IsGenericRigidityIndep d F ↔ IsRigidityIndepAt p F := by
  classical
  let allEdges : Finset (Sym2 V) :=
    ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).image (fun uv : V × V => s(uv.1, uv.2))
  let genIndepSets : Finset (Finset (Sym2 V)) :=
    allEdges.powerset.filter (fun F => IsGenericRigidityIndep d F)
  let U : Option (Finset (Sym2 V)) → Set (V → Fin d → ℝ) := fun i =>
    match i with
    | none => {p | InGeneralPosition p}
    | some F => {p | IsRigidityIndepAt p F}
  let Us : Finset (Option (Finset (Sym2 V))) :=
    insert none (genIndepSets.image some)
  have hUs : ∀ i ∈ Us, IsOpen (U i) ∧ Dense (U i) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact isOpen_dense_inGeneralPosition (exists_inGeneralPosition_momentCurve V d)
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hi'
      exact isOpen_dense_isRigidityIndepAt F (Finset.mem_filter.mp hF).2
  obtain ⟨p, hp⟩ := exists_mem_finset_inter_open_dense Us U hUs
  simp only [Set.mem_iInter] at hp
  refine ⟨p, hp none (Finset.mem_insert_self _ _), fun F => ?_⟩
  constructor
  · intro hF
    have hF_mem : F ∈ genIndepSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hF⟩
      intro e _
      refine Sym2.ind (fun u v => ?_) e
      exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩, rfl⟩
    exact hp (some F) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨F, hF_mem, rfl⟩))
  · intro hF
    exact ⟨p, hF⟩

/-! ### 5. Linear matroid and the generic rigidity matroid -/

noncomputable def linearIndepMatroid {α W : Type*} [DecidableEq α]
    [AddCommGroup W] [Module ℝ W] (E : Set α) (v : α → W) : Matroid α :=
  (IndepMatroid.ofFinset E
    (fun I : Finset α => (∀ x ∈ I, x ∈ E) ∧ LinearIndependent ℝ (fun x : I => v x.1))
    ⟨by simp, by
      rw [Fintype.linearIndependent_iff]
      rintro _ _ ⟨x, hx⟩
      simp at hx⟩
    (fun I J hJ hIJ =>
      ⟨fun x hx => hJ.1 x (hIJ hx),
        hJ.2.comp (fun x : I => ⟨x.1, hIJ x.2⟩)
          (fun _ _ hxy => Subtype.ext (congrArg (fun z : J => z.1) hxy))⟩)
    (fun I J hI hJ hcard => by
      by_contra hall
      have hspan_J : ∀ e ∈ J, v e ∈ Submodule.span ℝ (Set.range (fun x : I => v x.1)) := by
        intro e heJ
        by_contra hnot
        have heI : e ∉ I := fun h => hnot (Submodule.subset_span ⟨⟨e, h⟩, rfl⟩)
        have hins_E : ∀ x ∈ insert e I, x ∈ E := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxI
          · exact hJ.1 x heJ
          · exact hI.1 x hxI
        exact hall ⟨e, heJ, heI, hins_E, linearIndependent_insert_of_not_mem_span v hI.2 hnot⟩
      let S : Submodule ℝ W := Submodule.span ℝ (Set.range (fun x : I => v x.1))
      haveI : Module.Finite ℝ S := Module.Finite.span_of_finite ℝ (Set.finite_range _)
      let g : J → S := fun y => ⟨v y.1, hspan_J y.1 y.2⟩
      have hg : LinearIndependent ℝ g := hJ.2.of_comp S.subtype
      have hJ_le : Fintype.card J ≤ Module.finrank ℝ S := hg.fintype_card_le_finrank
      have hS_eq : Module.finrank ℝ S = Fintype.card I := finrank_span_eq_card hI.2
      rw [hS_eq, Fintype.card_coe, Fintype.card_coe] at hJ_le
      omega)
    (fun _ hI => by intro x hx; exact hI.1 x hx)).matroid

theorem linearIndepMatroid_E {α W : Type*} [DecidableEq α]
    [AddCommGroup W] [Module ℝ W] (E : Set α) (v : α → W) :
    (linearIndepMatroid E v).E = E := rfl

theorem linearIndepMatroid_indep_finset {α W : Type*} [DecidableEq α]
    [AddCommGroup W] [Module ℝ W] (E : Set α) (v : α → W) (I : Finset α) :
    (linearIndepMatroid E v).Indep (I : Set α) ↔
      (∀ x ∈ I, x ∈ E) ∧ LinearIndependent ℝ (fun x : I => v x.1) := by
  change (∀ J : Finset α, (J : Set α) ⊆ (I : Set α) →
      (∀ x ∈ J, x ∈ E) ∧ LinearIndependent ℝ (fun x : J => v x.1)) ↔ _
  constructor
  · intro h
    exact h I Set.Subset.rfl
  · intro h J hJ
    have hJI : J ⊆ I := Finset.coe_subset.mp hJ
    exact ⟨fun x hx => h.1 x (hJI hx),
      h.2.comp (fun x : J => ⟨x.1, hJI x.2⟩)
        (fun _ _ hxy => Subtype.ext (congrArg (Subtype.val : I → α) hxy))⟩

private noncomputable def universalGenericConfig (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    V → Fin d → ℝ :=
  (exists_universal_generic_config V d).choose

private lemma universalGenericConfig_spec (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    InGeneralPosition (universalGenericConfig V d) ∧
      ∀ F : Finset (Sym2 V),
        IsGenericRigidityIndep d F ↔ IsRigidityIndepAt (universalGenericConfig V d) F :=
  (exists_universal_generic_config V d).choose_spec

noncomputable def genericRigidityMatroid (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    Matroid (Sym2 V) :=
  linearIndepMatroid Set.univ (rigidityRow (universalGenericConfig V d))

theorem genericRigidityMatroid_E (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    (genericRigidityMatroid V d).E = Set.univ :=
  linearIndepMatroid_E Set.univ (rigidityRow (universalGenericConfig V d))

theorem genericRigidityMatroid_indep_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (F : Finset (Sym2 V)) :
    (genericRigidityMatroid V d).Indep (F : Set (Sym2 V)) ↔ IsGenericRigidityIndep d F := by
  rw [genericRigidityMatroid, linearIndepMatroid_indep_finset]
  simp only [Set.mem_univ, implies_true, true_and]
  exact ((universalGenericConfig_spec V d).2 F).symm

theorem genericRigidityMatroid_eRk_le_of_generic (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    ∃ p : V → Fin d → ℝ, InGeneralPosition p ∧
      ∀ F : Finset (Sym2 V),
        (genericRigidityMatroid V d).eRk (F : Set (Sym2 V)) = (edgeSetRigidityRank p F : ℕ∞) := by
  let p := universalGenericConfig V d
  have hp_spec := universalGenericConfig_spec V d
  refine ⟨p, hp_spec.1, fun F => ?_⟩
  let M := genericRigidityMatroid V d
  obtain ⟨I, hI⟩ := M.exists_isBasis' (F : Set (Sym2 V))
  have hIfin : I.Finite := F.finite_toSet.subset hI.subset
  let I₀ : Finset (Sym2 V) := hIfin.toFinset
  have hI₀_coe : (I₀ : Set (Sym2 V)) = I := hIfin.coe_toFinset
  have hI₀_sub : I₀ ⊆ F := Finset.coe_subset.mp (by rw [hI₀_coe]; exact hI.subset)
  have hI₀_ind : IsRigidityIndepAt p I₀ := by
    have hMi : M.Indep (I₀ : Set (Sym2 V)) := by rw [hI₀_coe]; exact hI.indep
    exact (hp_spec.2 I₀).mp ((genericRigidityMatroid_indep_iff I₀).mp hMi)
  have hspan_eq :
      Submodule.span ℝ (Set.range (fun e : F => rigidityRow p e.1)) =
        Submodule.span ℝ (Set.range (fun e : I₀ => rigidityRow p e.1)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨e, heF⟩, rfl⟩
      by_contra hnot
      have heI₀ : e ∉ I₀ := fun h => hnot (Submodule.subset_span ⟨⟨e, h⟩, rfl⟩)
      have hins_ind : IsRigidityIndepAt p (insert e I₀) :=
        linearIndependent_insert_of_not_mem_span (rigidityRow p) hI₀_ind hnot
      have hins_M : M.Indep ((insert e I₀ : Finset (Sym2 V)) : Set (Sym2 V)) :=
        (genericRigidityMatroid_indep_iff (insert e I₀)).mpr ((hp_spec.2 _).mpr hins_ind)
      rw [Finset.coe_insert, hI₀_coe] at hins_M
      have heI : e ∈ I := hI.mem_of_insert_indep (Finset.mem_coe.mpr heF) hins_M
      exact heI₀ (hIfin.mem_toFinset.mpr heI)
    · refine Submodule.span_mono ?_
      rintro _ ⟨⟨e, heI₀⟩, rfl⟩
      exact ⟨⟨e, hI₀_sub heI₀⟩, rfl⟩
  have hcard_eq : I₀.card = edgeSetRigidityRank p F := by
    rw [edgeSetRigidityRank, hspan_eq]
    have h1 := finrank_span_eq_card hI₀_ind
    rw [Fintype.card_coe] at h1
    exact h1.symm
  change M.eRk (F : Set (Sym2 V)) = (edgeSetRigidityRank p F : ℕ∞)
  rw [← hI.eRk_eq_eRk, hI.indep.eRk_eq_encard, ← hI₀_coe, Set.encard_coe_eq_coe_finsetCard,
    hcard_eq]

theorem exists_generalPosition_of_isGenericRigidityIndep {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : Finset (Sym2 V)} (hF : IsGenericRigidityIndep d F) :
    ∃ p : V → Fin d → ℝ, InGeneralPosition p ∧ IsRigidityIndepAt p F := by
  obtain ⟨p, hp_gp, hp_iff⟩ := exists_universal_generic_config V d
  exact ⟨p, hp_gp, (hp_iff F).mp hF⟩

theorem isGenericRigidityIndep_loopless {V : Type*} [DecidableEq V] {d : ℕ}
    {F : Finset (Sym2 V)} (hF : IsGenericRigidityIndep d F) :
    ∀ e ∈ F, ¬ e.IsDiag := by
  obtain ⟨p, hp⟩ := hF
  intro e he hdiag
  have hrow0 : rigidityRow p e = 0 := by
    revert hdiag
    refine Sym2.ind (fun u v h => ?_) e
    have huv : u = v := Sym2.mk_isDiag_iff.mp h
    subst huv
    funext xi
    simp [rigidityRow]
  have h1 : (if (⟨e, he⟩ : F) = ⟨e, he⟩ then (1 : ℝ) else 0) = 0 := by
    rw [IsRigidityIndepAt, Fintype.linearIndependent_iff] at hp
    refine hp (fun x : F => if x = ⟨e, he⟩ then (1 : ℝ) else 0) ?_ ⟨e, he⟩
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · rw [hx, hrow0, smul_zero]
    · rw [zero_smul]
  simp at h1

end Thomassen
