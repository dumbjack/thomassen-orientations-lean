import RigidityBase
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Thomassen

/-! ### Private linear-algebra and polynomial helpers -/

private lemma linearIndependent_rows_of_det_ne_zero' {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (hdet : M.det ≠ 0) :
    LinearIndependent ℝ (fun i j => M i j) := by
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  rw [Fintype.linearIndependent_iff]
  intro w hw k
  have hcol : ∀ j : m, ∑ i : m, w i * M i j = 0 := fun j => by
    simpa [Finset.sum_apply] using congrFun hw j
  calc w k
      = ∑ i : m, w i * (1 : Matrix m m ℝ) i k := by simp [Matrix.one_apply]
    _ = ∑ i : m, w i * (M * M⁻¹) i k := by rw [hinv]
    _ = ∑ i : m, ∑ j : m, w i * (M i j * M⁻¹ j k) := by
          simp_rw [Matrix.mul_apply, Finset.mul_sum]
    _ = ∑ j : m, ∑ i : m, w i * M i j * M⁻¹ j k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ j : m, (∑ i : m, w i * M i j) * M⁻¹ j k := by
          simp_rw [Finset.sum_mul]
    _ = 0 := by simp [hcol]

private lemma det_ne_zero_of_linearIndependent_rows' {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (hli : LinearIndependent ℝ (fun i j => M i j)) :
    M.det ≠ 0 := by
  have hrow : LinearIndependent ℝ M.row := by
    have heq : M.row = fun i j => M i j := funext fun i => Matrix.row_apply' M i
    rwa [heq]
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrow))

private lemma card_le_of_linearIndependent_fun {m n : Type*} [Fintype m] [Fintype n]
    (v : m → n → ℝ) (hv : LinearIndependent ℝ v) :
    Fintype.card m ≤ Fintype.card n := by
  calc Fintype.card m
      = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := (finrank_span_eq_card hv).symm
    _ ≤ Module.finrank ℝ (n → ℝ) := Submodule.finrank_le _
    _ = Fintype.card n := Module.finrank_fintype_fun_eq_card ℝ

private lemma exists_subset_linearIndependent_rows {m n : Type*} [Fintype m] [DecidableEq n]
    (A : m → n → ℝ) :
    ∀ k : ℕ, ∀ s : Finset n, s.card = k →
      LinearIndependent ℝ (fun i : m => fun j : s => A i j.1) →
      ∃ t : Finset n, t ⊆ s ∧ t.card = Fintype.card m ∧
        LinearIndependent ℝ (fun i : m => fun j : t => A i j.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hsk hli
    have hle : Fintype.card m ≤ s.card := by
      simpa [Fintype.card_coe] using
        card_le_of_linearIndependent_fun (fun i : m => fun j : s => A i j.1) hli
    by_cases heq : s.card = Fintype.card m
    · exact ⟨s, Finset.Subset.refl s, heq, hli⟩
    · have hlt : Fintype.card m < Fintype.card s := by
        rw [Fintype.card_coe]
        omega
      have hnot : ¬ LinearIndependent ℝ (fun j : s => fun i : m => A i j.1) := by
        intro hcol
        have hcol_le := card_le_of_linearIndependent_fun _ hcol
        omega
      rw [Fintype.linearIndependent_iff] at hnot
      obtain ⟨α, hα⟩ := Classical.not_forall.mp hnot
      obtain ⟨hα0, hαn⟩ := Classical.not_imp.mp hα
      obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp hαn
      have hα_i : ∀ i : m, α j₀ * A i j₀.1 =
          - ∑ j ∈ Finset.univ.erase j₀, α j * A i j.1 := by
        intro i
        have hi := congrFun hα0 i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hi
        linarith
      let s' : Finset n := s.erase j₀.1
      have hs'_sub : s' ⊆ s := Finset.erase_subset j₀.1 s
      have hs'_card : s'.card < k := by
        rw [← hsk]
        exact Finset.card_erase_lt_of_mem j₀.2
      have hli' : LinearIndependent ℝ (fun i : m => fun j : s' => A i j.1) := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro w hw
        have hw' : ∀ j : s', ∑ i : m, w i * A i j.1 = 0 := fun j => by
          simpa [Finset.sum_apply] using congrFun hw j
        have hw_j₀ : ∑ i : m, w i * A i j₀.1 = 0 := by
          have hmul : α j₀ * ∑ i : m, w i * A i j₀.1 = 0 := by
            calc α j₀ * ∑ i : m, w i * A i j₀.1
                = ∑ i : m, w i * (α j₀ * A i j₀.1) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    ring
              _ = ∑ i : m, - ∑ j ∈ Finset.univ.erase j₀, α j * (w i * A i j.1) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [hα_i i, mul_neg, Finset.mul_sum]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => ?_
                    ring
              _ = - ∑ j ∈ Finset.univ.erase j₀, α j * ∑ i : m, w i * A i j.1 := by
                    rw [Finset.sum_neg_distrib, Finset.sum_comm]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
              _ = 0 := by
                    have hzero :
                        ∑ j ∈ Finset.univ.erase j₀, α j * ∑ i : m, w i * A i j.1 = 0 := by
                      refine Finset.sum_eq_zero fun j hj => ?_
                      have hjne : j.1 ≠ j₀.1 := fun he =>
                        (Finset.mem_erase.mp hj).1 (Subtype.ext he)
                      rw [hw' ⟨j.1, Finset.mem_erase.mpr ⟨hjne, j.2⟩⟩, mul_zero]
                    rw [hzero, neg_zero]
          exact (mul_eq_zero.mp hmul).resolve_left hj₀
        apply hli w
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hj : j.1 = j₀.1
        · rw [hj]
          exact hw_j₀
        · exact hw' ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
      obtain ⟨t, hts', htc, htli⟩ := ih s'.card hs'_card s' rfl hli'
      exact ⟨t, hts'.trans hs'_sub, htc, htli⟩

private lemma exists_submatrix_det_ne_zero {m n : Type*}
    [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : m → n → ℝ) (s : Finset n)
    (hsupp : ∀ i : m, ∀ j : n, j ∉ s → A i j = 0)
    (hli : LinearIndependent ℝ A) :
    ∃ σ : m → n, (Matrix.of fun i j : m => A i (σ j)).det ≠ 0 := by
  have hlis : LinearIndependent ℝ (fun i : m => fun j : s => A i j.1) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro w hw
    apply hli w
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hj : j ∈ s
    · simpa [Finset.sum_apply] using congrFun hw ⟨j, hj⟩
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [hsupp i j hj, mul_zero]
  obtain ⟨t, _, htc, hlit⟩ := exists_subset_linearIndependent_rows A s.card s rfl hlis
  let e : m ≃ t := Fintype.equivOfCardEq (by rw [Fintype.card_coe, htc])
  refine ⟨fun j => (e j).1, ?_⟩
  apply det_ne_zero_of_linearIndependent_rows'
  rw [Fintype.linearIndependent_iff] at hlit ⊢
  intro w hw
  apply hlit w
  funext j
  simpa [Finset.sum_apply, Matrix.of_apply] using congrFun hw (e.symm j)

private lemma linearIndependent_of_submatrix_det_ne_zero {m n : Type*} [Fintype m] [DecidableEq m]
    (A : m → n → ℝ) (σ : m → n)
    (hdet : (Matrix.of fun i j : m => A i (σ j)).det ≠ 0) :
    LinearIndependent ℝ A := by
  have hli := linearIndependent_rows_of_det_ne_zero' (Matrix.of fun i j : m => A i (σ j)) hdet
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro w hw
  apply hli w
  funext j
  simpa [Finset.sum_apply, Matrix.of_apply] using congrFun hw (σ j)

private lemma exists_notMem_finset_real (s : Finset ℝ) : ∃ t : ℝ, t ∉ s := by
  by_cases hs : s.Nonempty
  · exact ⟨s.max' hs + 1, fun h => by linarith [s.le_max' _ h]⟩
  · exact ⟨0, fun h => hs ⟨0, h⟩⟩

private lemma exists_poly_eval_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ t : ℝ, p.eval t ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := exists_notMem_finset_real p.roots.toFinset
  refine ⟨t, fun hev => ht ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots']
  exact ⟨hp, hev⟩

private lemma eval_det_affine {m : Type*} [Fintype m] [DecidableEq m]
    (a b : Matrix m m ℝ) (t : ℝ) :
    (Matrix.of fun i j =>
      Polynomial.C (a i j) + Polynomial.X * Polynomial.C (b i j)).det.eval t =
    (Matrix.of fun i j => a i j + t * b i j).det := by
  change (Polynomial.evalRingHom t) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma exists_two_det_affine_ne_zero
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (a₁ b₁ : Matrix m₁ m₁ ℝ) (a₂ b₂ : Matrix m₂ m₂ ℝ)
    (h₁ : a₁.det ≠ 0) (h₂ : (Matrix.of fun i j => a₂ i j + b₂ i j).det ≠ 0) :
    ∃ t : ℝ,
      (Matrix.of fun i j => a₁ i j + t * b₁ i j).det ≠ 0 ∧
      (Matrix.of fun i j => a₂ i j + t * b₂ i j).det ≠ 0 := by
  let p₁ : Polynomial ℝ := (Matrix.of fun i j =>
    Polynomial.C (a₁ i j) + Polynomial.X * Polynomial.C (b₁ i j)).det
  let p₂ : Polynomial ℝ := (Matrix.of fun i j =>
    Polynomial.C (a₂ i j) + Polynomial.X * Polynomial.C (b₂ i j)).det
  have hp₁ : p₁ ≠ 0 := by
    intro hp
    apply h₁
    have hev : p₁.eval 0 = 0 := by rw [hp, Polynomial.eval_zero]
    dsimp only [p₁] at hev
    rw [eval_det_affine] at hev
    have heq : (Matrix.of fun i j => a₁ i j + 0 * b₁ i j) = a₁ := by
      ext i j
      simp
    rwa [heq] at hev
  have hp₂ : p₂ ≠ 0 := by
    intro hp
    apply h₂
    have hev : p₂.eval 1 = 0 := by rw [hp, Polynomial.eval_zero]
    dsimp only [p₂] at hev
    rw [eval_det_affine] at hev
    have heq : (Matrix.of fun i j => a₂ i j + 1 * b₂ i j) =
        Matrix.of fun i j => a₂ i j + b₂ i j := by
      ext i j
      simp
    rwa [heq] at hev
  obtain ⟨t, ht⟩ := exists_poly_eval_ne_zero (mul_ne_zero hp₁ hp₂)
  rw [Polynomial.eval_mul] at ht
  dsimp only [p₁, p₂] at ht
  rw [eval_det_affine, eval_det_affine] at ht
  exact ⟨t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩

/-! ### Basic `rigidityRow` identities -/

private lemma rigidityRow_mk {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (u v : V) (xi : V × Fin d) :
    rigidityRow p s(u, v) xi =
      (if xi.1 = u then p u xi.2 - p v xi.2 else 0) +
      (if xi.1 = v then p v xi.2 - p u xi.2 else 0) :=
  rfl

lemma rigidityRow_eq_zero_of_notMem {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) {e : Sym2 V} {z : V} (hz : z ∉ e) (i : Fin d) :
    rigidityRow p e (z, i) = 0 := by
  refine Sym2.ind (fun u v hz => ?_) e hz
  have hzu : z ≠ u := fun h => hz (Sym2.mem_iff.mpr (Or.inl h))
  have hzv : z ≠ v := fun h => hz (Sym2.mem_iff.mpr (Or.inr h))
  simp [rigidityRow_mk, hzu, hzv]

lemma rigidityRow_mk_left {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) {z u : V} (hzu : z ≠ u) (i : Fin d) :
    rigidityRow p s(z, u) (z, i) = p z i - p u i := by
  simp [rigidityRow_mk, hzu]

private lemma rigidityRow_affine {V : Type*} [DecidableEq V] {d : ℕ}
    (p q : V → Fin d → ℝ) (t : ℝ) (e : Sym2 V) (xi : V × Fin d) :
    rigidityRow (fun v i => p v i + t * (q v i - p v i)) e xi =
      rigidityRow p e xi + t * (rigidityRow q e xi - rigidityRow p e xi) := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [rigidityRow_mk]
  by_cases h1 : xi.1 = u <;> by_cases h2 : xi.1 = v
  · have huv : u = v := h1.symm.trans h2
    subst huv; simp [h1]
  · have hne : u ≠ v := fun h => h2 (h ▸ h1)
    simp [h1, h2, hne]; ring
  · have hne : u ≠ v := fun h => h1 (h ▸ h2)
    have hne' : v ≠ u := Ne.symm hne
    simp [h1, h2, hne, hne']; ring
  · simp [h1, h2]

/-! ### 1 & 2. Moment curve and general position -/

def momentCurve (d : ℕ) (t : ℝ) : Fin d → ℝ := fun i => t ^ (i.1 + 1)

theorem momentCurve_affineIndependent {d k : ℕ} (hk : k ≤ d + 1)
    {ts : Fin k → ℝ} (hts : Function.Injective ts) :
    AffineIndependent ℝ (fun i => momentCurve d (ts i)) := by
  cases k with
  | zero =>
    intro _ _ _ _ i
    exact Fin.elim0 i
  | succ k' =>
    let i₀ : Fin (k' + 1) := ⟨0, Nat.zero_lt_succ k'⟩
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (fun i => momentCurve d (ts i)) i₀]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w : Fin (k' + 1) → ℝ := fun i =>
      if h : i = i₀ then - ∑ j : { x : Fin (k' + 1) // x ≠ i₀ }, c j else c ⟨i, h⟩
    have hrest : ∀ g : { x : Fin (k' + 1) // x ≠ i₀ } → ℝ,
        ∑ j : { x : Fin (k' + 1) // x ≠ i₀ }, g j =
        ∑ i ∈ Finset.univ.erase i₀, if h : i = i₀ then 0 else g ⟨i, h⟩ := by
      intro g
      refine Finset.sum_bij (fun j _ => j.1)
        (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => by simp only [w, dif_neg j.2])
    have hsum_w : ∑ i : Fin (k' + 1), w i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h2 : ∑ i ∈ Finset.univ.erase i₀, w i =
          ∑ j : { x : Fin (k' + 1) // x ≠ i₀ }, c j := by
        rw [hrest c]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne := (Finset.mem_erase.mp hi).1
        simp only [w, dif_neg hne]
      have h1 : w i₀ = - ∑ j : { x : Fin (k' + 1) // x ≠ i₀ }, c j := dif_pos rfl
      rw [h1, h2]
      ring
    have hsum_m : ∀ r : Fin d, ∑ i : Fin (k' + 1), w i * ts i ^ (r.1 + 1) = 0 := by
      intro r
      have hcr := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
        Pi.zero_apply, momentCurve] at hcr
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h1 : w i₀ * ts i₀ ^ (r.1 + 1) =
          - ∑ j : { x : Fin (k' + 1) // x ≠ i₀ }, c j * ts i₀ ^ (r.1 + 1) := by
        have hw0 : w i₀ = - ∑ j : { x : Fin (k' + 1) // x ≠ i₀ }, c j := dif_pos rfl
        rw [hw0, neg_mul, Finset.sum_mul]
      have h2 : ∑ i ∈ Finset.univ.erase i₀, w i * ts i ^ (r.1 + 1) =
          ∑ j : { x : Fin (k' + 1) // x ≠ i₀ }, c j * ts j.1 ^ (r.1 + 1) := by
        rw [hrest (fun j => c j * ts j.1 ^ (r.1 + 1))]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne := (Finset.mem_erase.mp hi).1
        simp only [w, dif_neg hne]
      rw [h1, h2]
      have hcr' : ∑ j : { x : Fin (k' + 1) // x ≠ i₀ },
          (c j * ts j.1 ^ (r.1 + 1) - c j * ts i₀ ^ (r.1 + 1)) = 0 := by
        simpa [mul_sub] using hcr
      rw [Finset.sum_sub_distrib] at hcr'
      linarith
    have hvdet : (Matrix.vandermonde ts).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hts
    have hvli := linearIndependent_rows_of_det_ne_zero' (Matrix.vandermonde ts) hvdet
    have hw0 : ∀ i : Fin (k' + 1), w i = 0 := by
      apply (Fintype.linearIndependent_iff.mp hvli) w
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vandermonde_apply,
        Pi.zero_apply]
      rcases j with ⟨jval, hjlt⟩
      cases jval with
      | zero => simpa using hsum_w
      | succ m =>
        have hm : m < d := by omega
        exact hsum_m ⟨m, hm⟩
    intro j
    have hj := hw0 j.1
    simpa [w, j.2] using hj

theorem momentCurve_inGeneralPosition {V : Type*} (d : ℕ) {ι : V → ℝ}
    (hι : Function.Injective ι) :
    InGeneralPosition (fun v => momentCurve d (ι v)) := by
  intro S hS
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hts : Function.Injective (fun i : Fin S.card => ι (e i).1) :=
    hι.comp (Subtype.val_injective.comp e.injective)
  have hcomp := (momentCurve_affineIndependent hS hts).comp_embedding e.symm.toEmbedding
  have heq : ((fun i : Fin S.card => momentCurve d (ι (e i).1)) ∘ e.symm.toEmbedding) =
      fun v : S => momentCurve d (ι v.1) := by
    funext v
    simp
  rwa [← heq]

theorem exists_inGeneralPosition (V : Type*) [Fintype V] (d : ℕ) :
    ∃ p : V → Fin d → ℝ, InGeneralPosition p := by
  let ι : V → ℝ := fun v => ((Fintype.equivFin V v).1 : ℝ)
  refine ⟨fun v => momentCurve d (ι v), momentCurve_inGeneralPosition d ?_⟩
  intro u v huv
  exact (Fintype.equivFin V).injective (Fin.ext (Nat.cast_injective huv))

/-! ### 3. General-position difference vectors -/

theorem affineIndependent_insert_linearIndependent_sub {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} (hp : InGeneralPosition p) {z : V} {N : Finset V}
    (hz : z ∉ N) (hN : N.card ≤ d) :
    LinearIndependent ℝ (fun u : N => p z - p u.1) := by
  have hcard : (insert z N).card ≤ d + 1 :=
    (Finset.card_insert_le z N).trans (Nat.add_le_add_right hN 1)
  let z' : (insert z N : Finset V) := ⟨z, Finset.mem_insert_self z N⟩
  have hli :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (fun v : (insert z N : Finset V) => p v.1) z').mp
      (hp (insert z N) hcard)
  let e : { x : (insert z N : Finset V) // x ≠ z' } ≃ N :=
    { toFun := fun x => ⟨x.1.1, by
        rcases Finset.mem_insert.mp x.1.2 with h | h
        · exact (x.2 (Subtype.ext h)).elim
        · exact h⟩
      invFun := fun u => ⟨⟨u.1, Finset.mem_insert_of_mem u.2⟩, fun h =>
        hz (by have : u.1 = z := congrArg Subtype.val h; exact this ▸ u.2)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc u
  have hc' : ∑ x : { x : (insert z N : Finset V) // x ≠ z' }, c (e x) • (p x.1.1 -ᵥ p z) = 0 := by
    have h1 : ∑ x : { x : (insert z N : Finset V) // x ≠ z' }, c (e x) • (p x.1.1 -ᵥ p z) =
        ∑ y : N, c y • (p y.1 - p z) := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      change c (e x) • (p x.1.1 -ᵥ p z) = c (e x) • (p x.1.1 - p z)
      rw [vsub_eq_sub]
    rw [h1]
    funext i
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hci ⊢
    have hneg : ∑ y : N, c y * (p y.1 i - p z i) =
        - ∑ y : N, c y * (p z i - p y.1 i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hneg, hci, neg_zero]
  simpa using hli (fun x => c (e x)) hc' (e.symm u)

/-! ### 4. Henneberg 0-extension (`R05`) -/

theorem zeroExtension_preserves_indep {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {F : Finset (Sym2 V)} {z : V} {N : Finset V}
    (hzF : ∀ e ∈ F, z ∉ e) (hzN : z ∉ N)
    (hF : IsRigidityIndepAt p F)
    (hN : LinearIndependent ℝ (fun u : N => p z - p u.1)) :
    IsRigidityIndepAt p (F ∪ N.image (fun u => s(z, u))) := by
  let E : Finset (Sym2 V) := N.image (fun u => s(z, u))
  have hdisj : Disjoint F E := by
    rw [Finset.disjoint_left]
    intro e heF heE
    rcases Finset.mem_image.mp heE with ⟨u, _, rfl⟩
    exact hzF s(z, u) heF (Sym2.mem_iff.mpr (Or.inl rfl))
  have hinj : Set.InjOn (fun u => s(z, u)) (N : Set V) := by
    intro u _ v _ huv
    rcases Sym2.eq_iff.mp huv with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  unfold IsRigidityIndepAt at hF ⊢
  rw [Fintype.linearIndependent_iff] at hF hN ⊢
  intro c hc
  let cExt : Sym2 V → ℝ := fun e => if h : e ∈ F ∪ E then c ⟨e, h⟩ else 0
  have hc_sum : ∀ xi : V × Fin d,
      ∑ e ∈ F, cExt e * rigidityRow p e xi +
      ∑ u ∈ N, cExt s(z, u) * rigidityRow p s(z, u) xi = 0 := by
    intro xi
    have hxi := congrFun hc xi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hxi
    have hcoe : ∑ e ∈ F ∪ E, cExt e * rigidityRow p e xi = 0 := by
      rw [← hxi]
      refine Finset.sum_bij (fun e he => (⟨e, he⟩ : ↥(F ∪ E)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, e.2, Subtype.ext rfl⟩)
        (fun e he => by dsimp only [cExt]; rw [dif_pos he])
    rw [Finset.sum_union hdisj] at hcoe
    dsimp only [E] at hcoe
    rwa [Finset.sum_image hinj] at hcoe
  have hcN : ∀ u ∈ N, cExt s(z, u) = 0 := by
    have hN0 : ∑ u : N, cExt s(z, u.1) • (p z - p u.1) = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply]
      have hzi := hc_sum (z, i)
      have hF0 : ∑ e ∈ F, cExt e * rigidityRow p e (z, i) = 0 :=
        Finset.sum_eq_zero fun e he => by
          rw [rigidityRow_eq_zero_of_notMem p (hzF e he) i, mul_zero]
      rw [hF0, zero_add] at hzi
      rw [← hzi]
      refine Finset.sum_bij (fun u _ => u.1)
        (fun u _ => u.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ => by
          have hzu : z ≠ u.1 := fun h => hzN (h ▸ u.2)
          rw [rigidityRow_mk_left p hzu i])
    intro u hu
    exact hN (fun u : N => cExt s(z, u.1)) hN0 ⟨u, hu⟩
  have hcF : ∀ e ∈ F, cExt e = 0 := by
    have hF0 : ∑ e : F, cExt e.1 • rigidityRow p e.1 = 0 := by
      funext xi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hxi := hc_sum xi
      have hE0 : ∑ u ∈ N, cExt s(z, u) * rigidityRow p s(z, u) xi = 0 :=
        Finset.sum_eq_zero fun u hu => by rw [hcN u hu, zero_mul]
      rw [hE0, add_zero] at hxi
      rw [← hxi]
      refine Finset.sum_bij (fun e _ => e.1)
        (fun e _ => e.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    intro e he
    exact hF (fun e : F => cExt e.1) hF0 ⟨e, he⟩
  intro e
  have he : cExt e.1 = 0 := by
    rcases Finset.mem_union.mp e.2 with heF | heE
    · exact hcF e.1 heF
    · rcases Finset.mem_image.mp heE with ⟨u, hu, heq⟩
      rw [← heq]
      exact hcN u hu
  dsimp only [cExt] at he; rw [dif_pos e.2] at he; exact he

theorem zeroExtension_preserves_indep_of_generalPosition {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {F : Finset (Sym2 V)} {z : V} {N : Finset V}
    (hp : InGeneralPosition p)
    (hzF : ∀ e ∈ F, z ∉ e) (hzN : z ∉ N) (hN : N.card ≤ d)
    (hF : IsRigidityIndepAt p F) :
    IsRigidityIndepAt p (F ∪ N.image (fun u => s(z, u))) :=
  zeroExtension_preserves_indep hzF hzN hF
    (affineIndependent_insert_linearIndependent_sub hp hzN hN)

theorem zeroExtension_preserves_genericIndep {V : Type*} [DecidableEq V] {d : ℕ}
    {F : Finset (Sym2 V)} {z : V} {N : Finset V}
    (hzF : ∀ e ∈ F, z ∉ e) (hzN : z ∉ N) (hN : N.card ≤ d)
    (hF : IsGenericRigidityIndep d F) :
    IsGenericRigidityIndep d (F ∪ N.image (fun u => s(z, u))) := by
  obtain ⟨p, hp⟩ := hF
  let S : Finset V := insert z N
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let q : V → Fin d → ℝ := fun v =>
    if hv : v ∈ S then momentCurve d ((eS ⟨v, hv⟩).1 : ℝ) else 0
  have hqS : InGeneralPosition (fun v : S => q v.1) := by
    have heq : (fun v : S => q v.1) = fun v : S => momentCurve d ((eS v).1 : ℝ) :=
      funext fun v => dif_pos v.2
    rw [heq]
    exact momentCurve_inGeneralPosition d fun _ _ huv =>
      eS.injective (Fin.ext (Nat.cast_injective huv))
  let zS : S := ⟨z, Finset.mem_insert_self z N⟩
  let NS : Finset S := Finset.univ.erase zS
  have hzNS : zS ∉ NS := fun h => (Finset.mem_erase.mp h).1 rfl
  have hNS_card : NS.card ≤ d := by
    have h1 : NS.card + 1 = S.card := by
      simpa [NS] using Finset.card_erase_add_one (Finset.mem_univ zS)
    have h2 : S.card ≤ N.card + 1 := Finset.card_insert_le z N
    omega
  have hqNS := affineIndependent_insert_linearIndependent_sub hqS hzNS hNS_card
  let eN : N ≃ NS :=
    { toFun := fun u => ⟨⟨u.1, Finset.mem_insert_of_mem u.2⟩,
        Finset.mem_erase.mpr ⟨fun h => hzN (by have : u.1 = z := congrArg Subtype.val h; exact this ▸ u.2),
          Finset.mem_univ _⟩⟩
      invFun := fun x => ⟨x.1.1, by
        rcases Finset.mem_insert.mp x.1.2 with h | h
        · exact ((Finset.mem_erase.mp x.2).1 (Subtype.ext h)).elim
        · exact h⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hqN : LinearIndependent ℝ (fun u : N => q z - q u.1) := by
    rw [Fintype.linearIndependent_iff] at hqNS ⊢
    intro c hc u
    have hc' : ∑ x : NS, c (eN.symm x) • (q zS.1 - q x.1.1) = 0 := by
      rw [← hc]
      refine (Fintype.sum_equiv eN _ _ fun y => ?_).symm
      rw [Equiv.symm_apply_apply]
      rfl
    simpa using hqNS (fun x => c (eN.symm x)) hc' (eN u)
  let suppV : Finset V :=
    F.biUnion (Sym2.lift ⟨fun u v => ({u, v} : Finset V), fun u v => Finset.pair_comm u v⟩)
  let suppF : Finset (V × Fin d) := suppV ×ˢ Finset.univ
  have hsuppF : ∀ e : F, ∀ xi : V × Fin d, xi ∉ suppF → rigidityRow p e.1 xi = 0 := by
    intro e xi hxi
    refine rigidityRow_eq_zero_of_notMem p (fun hmem => hxi ?_) xi.2
    rw [Finset.mem_product]
    refine ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, ?_⟩, Finset.mem_univ xi.2⟩
    refine Sym2.ind (fun u v hmem => ?_) e.1 hmem
    rcases Sym2.mem_iff.mp hmem with h | h <;> simp [h]
  obtain ⟨σ, hσ⟩ := exists_submatrix_det_ne_zero (fun e : F => rigidityRow p e.1) suppF hsuppF hp
  obtain ⟨τ, hτ⟩ := exists_submatrix_det_ne_zero
    (fun u : N => q z - q u.1) Finset.univ (fun _ j hj => (hj (Finset.mem_univ j)).elim) hqN
  let a₁ : Matrix F F ℝ := Matrix.of fun i j => rigidityRow p i.1 (σ j)
  let b₁ : Matrix F F ℝ := Matrix.of fun i j =>
    rigidityRow q i.1 (σ j) - rigidityRow p i.1 (σ j)
  let a₂ : Matrix N N ℝ := Matrix.of fun i j => p z (τ j) - p i.1 (τ j)
  let b₂ : Matrix N N ℝ := Matrix.of fun i j =>
    (q z (τ j) - q i.1 (τ j)) - (p z (τ j) - p i.1 (τ j))
  have ha₂b₂ : (Matrix.of fun i j => a₂ i j + b₂ i j).det ≠ 0 := by
    have heq : (Matrix.of fun i j => a₂ i j + b₂ i j) =
        Matrix.of fun i j : N => (q z - q i.1) (τ j) := by
      ext i j
      simp only [Matrix.of_apply, Pi.sub_apply, a₂, b₂]
      ring
    rwa [heq]
  obtain ⟨t, ht₁, ht₂⟩ := exists_two_det_affine_ne_zero a₁ b₁ a₂ b₂ hσ ha₂b₂
  let r : V → Fin d → ℝ := fun v i => p v i + t * (q v i - p v i)
  have hrF : IsRigidityIndepAt r F := by
    refine linearIndependent_of_submatrix_det_ne_zero (fun e : F => rigidityRow r e.1) σ ?_
    have heq : (Matrix.of fun i j : F => rigidityRow r i.1 (σ j)) =
        Matrix.of fun i j : F => a₁ i j + t * b₁ i j := by
      ext i j
      simp only [Matrix.of_apply, a₁, b₁, r]
      exact rigidityRow_affine p q t i.1 (σ j)
    rwa [heq]
  have hrN : LinearIndependent ℝ (fun u : N => r z - r u.1) := by
    refine linearIndependent_of_submatrix_det_ne_zero (fun u : N => r z - r u.1) τ ?_
    have heq : (Matrix.of fun i j : N => (r z - r i.1) (τ j)) =
        Matrix.of fun i j : N => a₂ i j + t * b₂ i j := by
      ext i j
      simp only [Matrix.of_apply, Pi.sub_apply, a₂, b₂, r]
      ring
    rwa [heq]
  exact ⟨r, zeroExtension_preserves_indep hzF hzN hrF hrN⟩

/-! ### 5. `d`-backward-bounded independence -/

private lemma backwardBounded_indep_aux {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} (hp : InGeneralPosition p)
    {ord : V → ℕ} (hord : Function.Injective ord) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k → ∀ F : Finset (Sym2 V),
      (∀ e ∈ F, ∀ v ∈ e, v ∈ S) →
      (∀ e ∈ F, ¬ e.IsDiag) →
      (∀ z ∈ S, (S.filter (fun u => s(z, u) ∈ F ∧ ord u < ord z)).card ≤ d) →
      IsRigidityIndepAt p F := by
  intro k
  induction k with
  | zero =>
    intro S hS F hsupp _ _
    have hFempty : F = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      refine Sym2.ind (fun u v he => ?_) e he
      have hu : u ∈ S := hsupp s(u, v) he u (Sym2.mem_iff.mpr (Or.inl rfl))
      exact (Finset.card_pos.mpr ⟨u, hu⟩).ne' hS
    subst hFempty
    unfold IsRigidityIndepAt
    rw [Fintype.linearIndependent_iff]
    intro _ _ e
    exact False.elim (Finset.notMem_empty e.1 e.2)
  | succ k ih =>
    intro S hS F hsupp hloop hdeg
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hzS, hzmax⟩ := Finset.exists_max_image S ord hSne
    let F_old : Finset (Sym2 V) := F.filter (fun e => z ∉ e)
    let N : Finset V := (S.erase z).filter (fun u => s(z, u) ∈ F)
    have hF_eq : F = F_old ∪ N.image (fun u => s(z, u)) := by
      ext e
      simp only [F_old, N, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
      constructor
      · intro he
        by_cases hze : z ∈ e
        · right
          refine Sym2.ind (fun u v he hze => ?_) e he hze
          rcases Sym2.mem_iff.mp hze with hzu | hzv
          · refine ⟨v, ⟨⟨fun hvz => ?_, hsupp s(u, v) he v (Sym2.mem_iff.mpr (Or.inr rfl))⟩, ?_⟩,
              ?_⟩
            · exact hloop s(u, v) he (Sym2.mk_isDiag_iff.mpr (hzu.symm.trans hvz.symm))
            · rwa [hzu]
            · rw [hzu]
          · refine ⟨u, ⟨⟨fun huz => ?_, hsupp s(u, v) he u (Sym2.mem_iff.mpr (Or.inl rfl))⟩, ?_⟩,
              ?_⟩
            · exact hloop s(u, v) he (Sym2.mk_isDiag_iff.mpr (huz.trans hzv))
            · rw [hzv, Sym2.eq_swap]
              exact he
            · rw [hzv, Sym2.eq_swap]
        · exact Or.inl ⟨he, hze⟩
      · rintro (⟨he, _⟩ | ⟨_, ⟨_, he⟩, rfl⟩)
        · exact he
        · exact he
    have hS'_card : (S.erase z).card = k := by
      have := Finset.card_erase_add_one hzS
      omega
    have hFold_supp : ∀ e ∈ F_old, ∀ v ∈ e, v ∈ S.erase z := by
      intro e he v hv
      have he' := Finset.mem_filter.mp he
      exact Finset.mem_erase.mpr ⟨fun hvz => he'.2 (hvz ▸ hv), hsupp e he'.1 v hv⟩
    have hFold_loop : ∀ e ∈ F_old, ¬ e.IsDiag :=
      fun e he => hloop e (Finset.mem_filter.mp he).1
    have hFold_deg : ∀ w ∈ S.erase z,
        ((S.erase z).filter (fun u => s(w, u) ∈ F_old ∧ ord u < ord w)).card ≤ d := by
      intro w hw
      refine (Finset.card_le_card ?_).trans (hdeg w (Finset.mem_erase.mp hw).2)
      intro u hu
      simp only [F_old, Finset.mem_filter, Finset.mem_erase] at hu ⊢
      exact ⟨hu.1.2, hu.2.1.1, hu.2.2⟩
    have hFold_indep : IsRigidityIndepAt p F_old :=
      ih (S.erase z) hS'_card F_old hFold_supp hFold_loop hFold_deg
    have hzFold : ∀ e ∈ F_old, z ∉ e := fun e he => (Finset.mem_filter.mp he).2
    have hzN : z ∉ N := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hN_card : N.card ≤ d := by
      refine (Finset.card_le_card ?_).trans (hdeg z hzS)
      intro u hu
      simp only [N, Finset.mem_filter, Finset.mem_erase] at hu ⊢
      refine ⟨hu.1.2, hu.2, ?_⟩
      have hle : ord u ≤ ord z := hzmax u hu.1.2
      have hne : ord u ≠ ord z := fun heq => hu.1.1 (hord heq)
      omega
    rw [hF_eq]
    exact zeroExtension_preserves_indep_of_generalPosition hp hzFold hzN hN_card hFold_indep

theorem backwardBounded_indep_of_generalPosition {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} (hp : InGeneralPosition p)
    {ord : V → ℕ} (hord : Function.Injective ord)
    {F : Finset (Sym2 V)} (hloop : ∀ e ∈ F, ¬ e.IsDiag)
    (hdeg : ∀ z : V, (Finset.univ.filter (fun u : V => s(z, u) ∈ F ∧ ord u < ord z)).card ≤ d) :
    IsRigidityIndepAt p F :=
  backwardBounded_indep_aux hp hord Finset.univ.card Finset.univ rfl F
    (fun _ _ v _ => Finset.mem_univ v) hloop (fun z _ => hdeg z)

theorem backwardBounded_genericIndep {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    {ord : V → ℕ} (hord : Function.Injective ord)
    {F : Finset (Sym2 V)} (hloop : ∀ e ∈ F, ¬ e.IsDiag)
    (hdeg : ∀ z : V, (Finset.univ.filter (fun u : V => s(z, u) ∈ F ∧ ord u < ord z)).card ≤ d) :
    IsGenericRigidityIndep d F := by
  obtain ⟨p, hp⟩ := exists_inGeneralPosition V d
  exact ⟨p, backwardBounded_indep_of_generalPosition hp hord hloop hdeg⟩

theorem edgeSetRigidityRank_eq_card_of_indep {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {F : Finset (Sym2 V)} (hF : IsRigidityIndepAt p F) :
    edgeSetRigidityRank p F = F.card := by
  unfold edgeSetRigidityRank
  rw [finrank_span_eq_card hF, Fintype.card_coe]

theorem backwardBounded_rank_of_generalPosition {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} (hp : InGeneralPosition p)
    {ord : V → ℕ} (hord : Function.Injective ord)
    {F : Finset (Sym2 V)} (hloop : ∀ e ∈ F, ¬ e.IsDiag)
    (hdeg : ∀ z : V, (Finset.univ.filter (fun u : V => s(z, u) ∈ F ∧ ord u < ord z)).card ≤ d) :
    edgeSetRigidityRank p F = F.card :=
  edgeSetRigidityRank_eq_card_of_indep
    (backwardBounded_indep_of_generalPosition hp hord hloop hdeg)

/-! ### 6. Complete-graph independence corollaries -/

theorem complete_le_d_indep {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} (hp : InGeneralPosition p)
    (hcard : Fintype.card V ≤ d + 1) :
    IsRigidityIndepAt p (⊤ : SimpleGraph V).edgeFinset := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let ord : V → ℕ := fun v => (eV v).1
  have hord : Function.Injective ord := fun _ _ h => eV.injective (Fin.ext h)
  have hloop : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, ¬ e.IsDiag := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine Sym2.ind (fun u v he hdiag => ?_) e he
    exact ((by simpa using he : u ≠ v)) (Sym2.mk_isDiag_iff.mp hdiag)
  refine backwardBounded_indep_of_generalPosition hp hord hloop fun z => ?_
  have hsub : Finset.univ.filter (fun u : V =>
      s(z, u) ∈ (⊤ : SimpleGraph V).edgeFinset ∧ ord u < ord z) ⊆ Finset.univ.erase z := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hu ⊢
    intro huz
    rw [huz] at hu
    exact Nat.lt_irrefl _ hu.2
  have hle : (Finset.univ.erase z).card ≤ d := by
    have := Finset.card_erase_add_one (Finset.mem_univ z)
    rw [Finset.card_univ] at this
    omega
  exact (Finset.card_le_card hsub).trans hle

private lemma sum_range_add_one_eq_choose (d : ℕ) :
    ∑ i ∈ Finset.range d, (i + 1) = (d + 1).choose 2 := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]

theorem exists_complete_indep_card_tight {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (hcard : d ≤ Fintype.card V) :
    ∃ F : Finset (Sym2 V),
      F ⊆ (⊤ : SimpleGraph V).edgeFinset ∧
      IsGenericRigidityIndep d F ∧
      F.card + (d + 1).choose 2 = d * Fintype.card V := by
  let n : ℕ := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let ord : V → ℕ := fun v => (eV v).1
  have hord : Function.Injective ord := fun _ _ h => eV.injective (Fin.ext h)
  let P : Finset (V × V) :=
    Finset.univ.filter (fun uv : V × V => ord uv.1 < ord uv.2 ∧ ord uv.1 < d)
  let F : Finset (Sym2 V) := P.image (fun uv => s(uv.1, uv.2))
  have hsub : F ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    intro h
    have h' : u = v := h
    exact Nat.lt_irrefl _ (h' ▸ huv.1)
  have hloop : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he
    have he' := SimpleGraph.mem_edgeFinset.mp (hsub he)
    refine Sym2.ind (fun u v he' hdiag => ?_) e he'
    exact ((by simpa using he' : u ≠ v)) (Sym2.mk_isDiag_iff.mp hdiag)
  have hdeg : ∀ z : V,
      (Finset.univ.filter (fun u : V => s(z, u) ∈ F ∧ ord u < ord z)).card ≤ d := by
    intro z
    refine (Finset.card_le_card_of_injOn ord ?_ (fun _ _ _ _ h => hord h)).trans_eq
      (Finset.card_range d)
    intro u hu
    have hu' := Finset.mem_coe.mp hu
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    simp only [Finset.mem_coe, Finset.mem_range]
    rcases Finset.mem_image.mp hu'.1 with ⟨⟨a, b⟩, hab, heq⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hu'.2 (Nat.lt_asymm hab.1)
    · exact hab.2
  have hinj : Set.InjOn (fun uv : V × V => s(uv.1, uv.2)) (P : Set (V × V)) := by
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨huv, hvu⟩
    · exact Prod.ext hu hv
    · have h1 := h₁.1
      have h2 := h₂.1
      have hu1 : u₁ = v₂ := huv
      have hv1 : v₁ = u₂ := hvu
      have ha : ord u₁ < ord v₁ := h1
      have hb : ord u₂ < ord v₂ := h2
      rw [hu1, hv1] at ha
      omega
  let Q : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range d).sigma fun i => (Finset.range n).filter fun j => i < j
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun uv _ => (⟨ord uv.1, ord uv.2⟩ : Σ _ : ℕ, ℕ))
      (fun uv huv => ?_)
      (fun _ _ _ _ h =>
        Prod.ext (hord (congrArg Sigma.fst h))
          (hord (congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h)))
      (fun p hp => ?_)
    · simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
        Finset.mem_range] at huv ⊢
      exact ⟨huv.2, (eV uv.2).2, huv.1⟩
    · rcases p with ⟨i, j⟩
      simp only [Q, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
      have hi : i < n := lt_of_lt_of_le hp.1 hcard
      refine ⟨(eV.symm ⟨i, hi⟩, eV.symm ⟨j, hp.2.1⟩), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ord, Equiv.apply_symm_apply]
        exact ⟨hp.2.2, hp.1⟩
      · simp [ord]
  refine ⟨F, hsub, backwardBounded_genericIndep d hord hloop hdeg, ?_⟩
  calc F.card + (d + 1).choose 2
      = P.card + (d + 1).choose 2 := by rw [Finset.card_image_of_injOn hinj]
    _ = Q.card + ∑ i ∈ Finset.range d, (i + 1) := by rw [hPQ, sum_range_add_one_eq_choose]
    _ = ∑ i ∈ Finset.range d, ((Finset.range n).filter (fun j => i < j)).card +
        ∑ i ∈ Finset.range d, (i + 1) := by rw [Finset.card_sigma]
    _ = ∑ i ∈ Finset.range d, (((Finset.range n).filter (fun j => i < j)).card + (i + 1)) := by
          exact Finset.sum_add_distrib.symm
    _ = ∑ _i ∈ Finset.range d, n := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hid : i < d := Finset.mem_range.mp hi
          have hcomp : (Finset.range n).filter (fun j => ¬ i < j) = Finset.range (i + 1) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          have htot := Finset.card_filter_add_card_filter_not
            (s := Finset.range n) (p := fun j => i < j)
          rw [hcomp, Finset.card_range, Finset.card_range] at htot
          exact htot
    _ = d * Fintype.card V := by simp [n]

end Thomassen
