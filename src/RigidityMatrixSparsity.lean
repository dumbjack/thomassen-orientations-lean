import RigidityBase
import MainReduction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Thomassen

/-! ### 1. Standard dot product, orthogonality bound, and rigidity maps -/

def dotProd {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

private lemma dotProd_comm {d : ℕ} (x y : Fin d → ℝ) : dotProd x y = dotProd y x := by
  unfold dotProd
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dotProd_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    dotProd x (y + z) = dotProd x y + dotProd x z := by
  unfold dotProd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma dotProd_smul_right {d : ℕ} (x : Fin d → ℝ) (c : ℝ) (y : Fin d → ℝ) :
    dotProd x (c • y) = c * dotProd x y := by
  unfold dotProd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma dotProd_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    dotProd (c • x) y = c * dotProd x y := by
  rw [dotProd_comm, dotProd_smul_right, dotProd_comm]

private lemma dotProd_zero_right {d : ℕ} (x : Fin d → ℝ) : dotProd x 0 = 0 := by
  simp [dotProd]

private lemma dotProd_sum_left {ι : Type*} {d : ℕ} (s : Finset ι)
    (a : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    dotProd (∑ i ∈ s, a i) y = ∑ i ∈ s, dotProd (a i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotProd]
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks, Finset.sum_insert hks, dotProd_comm, dotProd_add_right,
      dotProd_comm y (a k), dotProd_comm y (∑ i ∈ s, a i), ih]

private lemma sum_mul_self_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (h : ∑ i : ι, x i * x i = 0) : x = 0 := by
  have hall : ∀ i ∈ (Finset.univ : Finset ι), x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).mp h
  funext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma dotProd_self_eq_zero {d : ℕ} {x : Fin d → ℝ} (h : dotProd x x = 0) : x = 0 :=
  sum_mul_self_eq_zero h

private lemma inf_eq_bot_of_orth {ι : Type*} [Fintype ι] {R K : Submodule ℝ (ι → ℝ)}
    (h : ∀ r ∈ R, ∀ k ∈ K, ∑ i : ι, r i * k i = 0) : R ⊓ K = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨hxR, hxK⟩
  rw [Submodule.mem_bot]
  exact sum_mul_self_eq_zero (h x hxR x hxK)

private lemma finrank_add_le_of_orth {ι : Type*} [Fintype ι] {R K : Submodule ℝ (ι → ℝ)}
    (h : ∀ r ∈ R, ∀ k ∈ K, ∑ i : ι, r i * k i = 0) :
    Module.finrank ℝ R + Module.finrank ℝ K ≤ Fintype.card ι := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq R K
  have hinf : Module.finrank ℝ ↥(R ⊓ K) = 0 := by
    rw [inf_eq_bot_of_orth h]
    simp
  have h2 : Module.finrank ℝ ↥(R ⊔ K) ≤ Module.finrank ℝ (ι → ℝ) := Submodule.finrank_le (R ⊔ K)
  rw [Module.finrank_pi ℝ] at h2
  omega

private lemma dotProd_diff_symm {V : Type*} {d : ℕ}
    (p f : V → Fin d → ℝ) (u v : V) :
    dotProd (p u - p v) (f u - f v) = dotProd (p v - p u) (f v - f u) := by
  unfold dotProd
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

def rigidityVelMap {V : Type*} {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V)) :
    (V → Fin d → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun f e := Sym2.lift ⟨fun u v => dotProd (p u - p v) (f u - f v), dotProd_diff_symm p f⟩ e.1
  map_add' f g := by
    funext ⟨e, _⟩
    dsimp only
    induction e using Sym2.ind with
    | _ u v =>
    simp only [Sym2.lift_mk, Pi.add_apply, dotProd]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  map_smul' c f := by
    funext ⟨e, _⟩
    dsimp only
    induction e using Sym2.ind with
    | _ u v =>
    simp only [Sym2.lift_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dotProd]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem dotProd_rigidityRow {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (e : Sym2 V) (f : V → Fin d → ℝ) :
    ∑ xi : V × Fin d, rigidityRow p e xi * f xi.1 xi.2 =
      Sym2.lift ⟨fun u v => dotProd (p u - p v) (f u - f v), dotProd_diff_symm p f⟩ e := by
  refine Sym2.ind (fun u v => ?_) e
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  simp only [rigidityRow, Sym2.lift_mk, dotProd]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Pi.sub_apply]
  rw [if_pos (Finset.mem_univ u), if_pos (Finset.mem_univ v)]
  ring

private def linCombMap {ι M : Type*} [Fintype ι] [AddCommMonoid M] [Module ℝ M]
    (v : ι → M) : (ι → ℝ) →ₗ[ℝ] M where
  toFun c := ∑ i : ι, c i • v i
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma range_linCombMap {ι M : Type*} [Fintype ι] [AddCommMonoid M] [Module ℝ M]
    (v : ι → M) : LinearMap.range (linCombMap v) = Submodule.span ℝ (Set.range v) := by
  classical
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    change ∑ j : ι, (if j = i then (1 : ℝ) else 0) • v j = v i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private lemma finrank_span_eq_card_of_linIndep {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℝ M] {v : ι → M} (hv : LinearIndependent ℝ v) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = Fintype.card ι := by
  rw [← range_linCombMap v]
  have hinj : Function.Injective (linCombMap v) := by
    intro c₁ c₂ h
    have h0 : ∑ i : ι, (c₁ i - c₂ i) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
      exact h
    have hzero := Fintype.linearIndependent_iff.mp hv (fun i => c₁ i - c₂ i) h0
    funext i
    linarith [hzero i]
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi ℝ]

def rigidityColMap {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V)) :
    (F → ℝ) →ₗ[ℝ] (V × Fin d → ℝ) :=
  linCombMap (fun e : F => rigidityRow p e.1)

theorem range_rigidityColMap {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V)) :
    LinearMap.range (rigidityColMap p F) =
      Submodule.span ℝ (Set.range (fun e : F => rigidityRow p e.1)) :=
  range_linCombMap (fun e : F => rigidityRow p e.1)

theorem edgeSetRigidityRank_eq_finrank_range {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V)) :
    edgeSetRigidityRank p F = Module.finrank ℝ (LinearMap.range (rigidityColMap p F)) := by
  rw [edgeSetRigidityRank, range_rigidityColMap]

theorem edgeSetRigidityRank_add_finrank_ker_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V)) :
    edgeSetRigidityRank p F + Module.finrank ℝ (LinearMap.ker (rigidityVelMap p F)) ≤
      d * Fintype.card V := by
  let uncurry : (V → Fin d → ℝ) →ₗ[ℝ] (V × Fin d → ℝ) :=
    { toFun := fun f xi => f xi.1 xi.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have huncurry_inj : Function.Injective uncurry := by
    intro f g h
    funext v i
    exact congrFun h (v, i)
  let R : Submodule ℝ (V × Fin d → ℝ) := LinearMap.range (rigidityColMap p F)
  let K : Submodule ℝ (V × Fin d → ℝ) :=
    LinearMap.range (uncurry.comp (LinearMap.ker (rigidityVelMap p F)).subtype)
  have horth : ∀ r ∈ R, ∀ k ∈ K, ∑ xi : V × Fin d, r xi * k xi = 0 := by
    rintro _ ⟨c, rfl⟩ _ ⟨⟨f, hf⟩, rfl⟩
    change ∑ xi : V × Fin d, (∑ e : F, c e • rigidityRow p e.1) xi * f xi.1 xi.2 = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [dotProd_rigidityRow]
    have he : rigidityVelMap p F f e = 0 := congrFun hf e
    exact mul_eq_zero_of_right (c e) he
  have hsum := finrank_add_le_of_orth horth
  rw [Fintype.card_prod, Fintype.card_fin] at hsum
  have hcomp_inj :
      Function.Injective (uncurry.comp (LinearMap.ker (rigidityVelMap p F)).subtype) :=
    huncurry_inj.comp Subtype.val_injective
  have hK : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker (rigidityVelMap p F)) :=
    LinearMap.finrank_range_of_inj hcomp_inj
  rw [edgeSetRigidityRank_eq_finrank_range p F, ← hK]
  have hmul : Fintype.card V * d = d * Fintype.card V := Nat.mul_comm _ _
  linarith

/-! ### 2. Skew-symmetric matrices and their dimension -/

private lemma choose_two_succ (d : ℕ) : (d + 1).choose 2 = d + d.choose 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]

def skewSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | A.transpose = -A}
  add_mem' {A B} hA hB := by
    show (A + B).transpose = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by
    show (0 : Matrix (Fin d) (Fin d) ℝ).transpose = -0
    rw [Matrix.transpose_zero, neg_zero]
  smul_mem' c {A} hA := by
    show (c • A).transpose = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

private abbrev SkewIdx (d : ℕ) := {q : Fin d × Fin d // q.1 < q.2}

private lemma card_skewIdx (d : ℕ) : Fintype.card (SkewIdx d) = d.choose 2 := by
  induction d with
  | zero =>
    haveI : IsEmpty (SkewIdx 0) := ⟨fun ⟨⟨i, _⟩, _⟩ => Fin.elim0 i⟩
    rw [Fintype.card_eq_zero]
    rfl
  | succ d ih =>
    let e : SkewIdx d ⊕ Fin d ≃ SkewIdx (d + 1) :=
      { toFun := fun
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
          | Sum.inr i => ⟨⟨i.castSucc, Fin.last d⟩, by
              simp [Fin.lt_def, i.isLt]⟩
        invFun := fun ⟨⟨i, j⟩, hij⟩ =>
          if hj : j.val < d then
            Sum.inl ⟨⟨⟨i.val, lt_trans (Fin.lt_def.mp hij) hj⟩, ⟨j.val, hj⟩⟩,
              Fin.lt_def.mpr (Fin.lt_def.mp hij)⟩
          else
            Sum.inr ⟨i.val, by
              have hij' : i.val < j.val := Fin.lt_def.mp hij
              have hj' : j.val < d + 1 := j.isLt
              omega⟩
        left_inv := by
          rintro (⟨⟨i, j⟩, _⟩ | i)
          · dsimp only
            rw [dif_pos (by simp [j.isLt])]
            exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
          · dsimp only
            rw [dif_neg (by simp)]
            exact congrArg Sum.inr (Fin.ext rfl)
        right_inv := by
          rintro ⟨⟨_, j⟩, _⟩
          dsimp only
          by_cases hj : j.val < d
          · rw [dif_pos hj]
            exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          · rw [dif_neg hj]
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext rfl
            · apply Fin.ext
              simp only [Fin.val_last]
              have hj' : j.val < d + 1 := j.isLt
              omega }
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih, choose_two_succ]
    omega

private def skewBasisElem {d : ℕ} (q : SkewIdx d) : skewSubmodule d :=
  ⟨Matrix.of fun r c =>
    (if r = q.1.1 ∧ c = q.1.2 then (1 : ℝ) else 0) -
    (if r = q.1.2 ∧ c = q.1.1 then (1 : ℝ) else 0), by
    show (Matrix.of _).transpose = -Matrix.of _
    ext r c
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    have h1 : (c = q.1.1 ∧ r = q.1.2) ↔ (r = q.1.2 ∧ c = q.1.1) := and_comm
    have h2 : (c = q.1.2 ∧ r = q.1.1) ↔ (r = q.1.1 ∧ c = q.1.2) := and_comm
    simp only [h1, h2]
    ring⟩

private def skewProj (d : ℕ) : skewSubmodule d →ₗ[ℝ] (SkewIdx d → ℝ) where
  toFun A q := A.1 q.1.1 q.1.2
  map_add' _ _ := by
    funext q
    simp only [Submodule.coe_add, Matrix.add_apply, Pi.add_apply]
  map_smul' _ _ := by
    funext q
    simp only [SetLike.val_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private lemma skewProj_basisElem {d : ℕ} (t q : SkewIdx d) :
    (skewBasisElem t).1 q.1.1 q.1.2 = if t = q then 1 else 0 := by
  simp only [skewBasisElem, Matrix.of_apply]
  have h2 : ¬ (q.1.1 = t.1.2 ∧ q.1.2 = t.1.1) := by
    rintro ⟨ha, hb⟩
    have hq : q.1.1 < q.1.2 := q.2
    have ht : t.1.1 < t.1.2 := t.2
    rw [ha, hb] at hq
    exact not_lt_of_gt hq ht
  rw [if_neg h2, sub_zero]
  by_cases htq : t = q
  · subst htq
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
  · have h1 : ¬ (q.1.1 = t.1.1 ∧ q.1.2 = t.1.2) := by
      rintro ⟨ha, hb⟩
      exact htq (Subtype.ext (Prod.ext ha.symm hb.symm))
    rw [if_neg h1, if_neg htq]

private lemma skewProj_injective (d : ℕ) : Function.Injective (skewProj d) := by
  intro A B h
  apply Subtype.ext
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact congrFun h ⟨(i, j), hij⟩
  · have hA := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) A.2
    have hB := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) B.2
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hA hB
    linarith
  · have hA := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) A.2
    have hB := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) B.2
    have hij : A.1 j i = B.1 j i := congrFun h ⟨(j, i), hji⟩
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hA hB
    linarith

private lemma skewProj_inv (d : ℕ) (c : SkewIdx d → ℝ) :
    skewProj d (∑ t : SkewIdx d, c t • skewBasisElem t) = c := by
  funext q
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q]
  · rw [map_smul, Pi.smul_apply, smul_eq_mul]
    change c q * (skewBasisElem q).1 q.1.1 q.1.2 = c q
    rw [skewProj_basisElem, if_pos rfl, mul_one]
  · intro t _ htq
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    change c t * (skewBasisElem t).1 q.1.1 q.1.2 = 0
    rw [skewProj_basisElem, if_neg htq, mul_zero]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

private def skewEquiv (d : ℕ) : skewSubmodule d ≃ₗ[ℝ] (SkewIdx d → ℝ) where
  toFun := skewProj d
  invFun c := ∑ t : SkewIdx d, c t • skewBasisElem t
  map_add' := (skewProj d).map_add'
  map_smul' := (skewProj d).map_smul'
  left_inv A := skewProj_injective d (skewProj_inv d (skewProj d A))
  right_inv c := skewProj_inv d c

theorem finrank_skewSubmodule (d : ℕ) :
    Module.finrank ℝ (skewSubmodule d) = d.choose 2 := by
  rw [(skewEquiv d).finrank_eq, Module.finrank_pi ℝ, card_skewIdx d]

/-! ### 3. Infinitesimal rigid motions, orthogonality, and injectivity -/

private lemma mulVec_add_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    A.mulVec (x + y) = A.mulVec x + A.mulVec y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma mulVec_sub_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    A.mulVec (x - y) = A.mulVec x - A.mulVec y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma mulVec_smul_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : Fin d → ℝ) :
    A.mulVec (c • x) = c • A.mulVec x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma matrix_eq_zero_of_mulVec_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ x : Fin d → ℝ, A.mulVec x = 0) : A = 0 := by
  ext i j
  have hi := congrFun (h (fun k => if k = j then 1 else 0)) i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single j] at hi
  · simpa using hi
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma dotProd_mulVec_skew {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) (x y : Fin d → ℝ) :
    dotProd x (A.mulVec y) = -dotProd y (A.mulVec x) := by
  simp only [dotProd, Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hij : A i j = -A j i := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) hA
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  rw [hij]
  ring

private lemma dotProd_mulVec_self_of_skew {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) (x : Fin d → ℝ) :
    dotProd x (A.mulVec x) = 0 := by
  linarith [dotProd_mulVec_skew hA x x]

def rigidMotionMap {V : Type*} {d : ℕ} (p : V → Fin d → ℝ) :
    (skewSubmodule d × (Fin d → ℝ)) →ₗ[ℝ] (V × Fin d → ℝ) where
  toFun ab xi := (ab.1.1.mulVec (p xi.1)) xi.2 + ab.2 xi.2
  map_add' ab₁ ab₂ := by
    funext ⟨v, i⟩
    dsimp only
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply,
      Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c ab := by
    funext ⟨v, i⟩
    dsimp only
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply,
      Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

theorem rigidMotionMap_orth {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (ab : skewSubmodule d × (Fin d → ℝ)) (e : Sym2 V) :
    ∑ xi : V × Fin d, rigidityRow p e xi * rigidMotionMap p ab xi = 0 := by
  rcases ab with ⟨⟨A, hA⟩, b⟩
  let f : V → Fin d → ℝ := fun v i => (A.mulVec (p v)) i + b i
  change ∑ xi : V × Fin d, rigidityRow p e xi * f xi.1 xi.2 = 0
  rw [dotProd_rigidityRow]
  refine Sym2.ind (fun u v => ?_) e
  simp only [Sym2.lift_mk]
  have hf : f u - f v = A.mulVec (p u - p v) := by
    funext i
    simp only [f, Pi.sub_apply, mulVec_sub_eq]
    ring
  rw [hf]
  exact dotProd_mulVec_self_of_skew hA (p u - p v)

theorem skew_eq_zero_of_vanish_on_codim_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) (W : Submodule ℝ (Fin d → ℝ))
    (hW : d ≤ Module.finrank ℝ W + 1) (hvan : ∀ w ∈ W, A.mulVec w = 0) : A = 0 := by
  by_cases htop : W = ⊤
  · apply matrix_eq_zero_of_mulVec_eq_zero
    intro x
    apply hvan
    rw [htop]
    trivial
  · have hlt : Module.finrank ℝ W < d := by
      have h := Submodule.finrank_lt htop
      rw [Module.finrank_fin_fun ℝ] at h
      exact h
    let b := Module.finBasis ℝ W
    let φ : (Fin d → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
      { toFun := fun x i => dotProd (b i).1 x
        map_add' := fun x y => by funext i; exact dotProd_add_right (b i).1 x y
        map_smul' := fun c x => by funext i; simpa using dotProd_smul_right (b i).1 c x }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hdom : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
      have hran : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ W := by
        have h := Submodule.finrank_le (LinearMap.range φ)
        rw [Module.finrank_fin_fun ℝ] at h
        exact h
      omega
    have hex_n : ∃ n ∈ LinearMap.ker φ, n ≠ 0 := by
      by_contra hall
      have hbot : LinearMap.ker φ = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        by_contra hx0
        exact hall ⟨x, hx, hx0⟩
      rw [hbot] at hker_pos
      simp at hker_pos
    rcases hex_n with ⟨n, hn_ker, hn_ne⟩
    have hn_orth : ∀ w ∈ W, dotProd w n = 0 := by
      intro w hw
      have hrep : ∑ i, b.repr ⟨w, hw⟩ i • (b i).1 = w := by
        have hsum := congrArg W.subtype (b.sum_repr ⟨w, hw⟩)
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using hsum
      rw [← hrep, dotProd_sum_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dotProd_smul_left]
      have hi : dotProd (b i).1 n = 0 := congrFun hn_ker i
      rw [hi, mul_zero]
    have hn_not_mem : n ∉ W := fun hnW => hn_ne (dotProd_self_eq_zero (hn_orth n hnW))
    have hsup_top : W ⊔ Submodule.span ℝ {n} = ⊤ := by
      have hstrict : W < W ⊔ Submodule.span ℝ {n} := by
        refine lt_of_le_of_ne le_sup_left fun heq => hn_not_mem ?_
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton n))
      have hlt2 : Module.finrank ℝ W < Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {n}) :=
        Submodule.finrank_strictMono hstrict
      have hle2 : Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {n}) ≤ d := by
        have h := Submodule.finrank_le (W ⊔ Submodule.span ℝ {n})
        rw [Module.finrank_fin_fun ℝ] at h
        exact h
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun ℝ]
      omega
    have hAn_mem : A.mulVec n ∈ W ⊔ Submodule.span ℝ {n} := by
      rw [hsup_top]
      trivial
    rcases Submodule.mem_sup.mp hAn_mem with ⟨w, hw, z, hz, hAn_eq⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    have hc : c = 0 := by
      have h1 : dotProd n (A.mulVec n) = 0 := dotProd_mulVec_self_of_skew hA n
      rw [← hAn_eq, dotProd_add_right, dotProd_smul_right, dotProd_comm n w, hn_orth w hw,
        zero_add] at h1
      rcases mul_eq_zero.mp h1 with hcz | hnn
      · exact hcz
      · exact absurd (dotProd_self_eq_zero hnn) hn_ne
    have hAn_in_W : A.mulVec n ∈ W := by
      rw [← hAn_eq, hc, zero_smul, add_zero]
      exact hw
    have hAn_orth_W : ∀ u ∈ W, dotProd u (A.mulVec n) = 0 := by
      intro u hu
      rw [dotProd_mulVec_skew hA u n, hvan u hu, dotProd_zero_right, neg_zero]
    have hAn_zero : A.mulVec n = 0 :=
      dotProd_self_eq_zero (hAn_orth_W (A.mulVec n) hAn_in_W)
    apply matrix_eq_zero_of_mulVec_eq_zero
    intro x
    have hx_mem : x ∈ W ⊔ Submodule.span ℝ {n} := by
      rw [hsup_top]
      trivial
    rcases Submodule.mem_sup.mp hx_mem with ⟨wx, hwx, zx, hzx, hx_eq⟩
    rcases Submodule.mem_span_singleton.mp hzx with ⟨cx, rfl⟩
    rw [← hx_eq, mulVec_add_eq, mulVec_smul_eq, hvan wx hwx, hAn_zero, smul_zero, add_zero]

theorem rigidMotionMap_injective {V : Type*} {d : ℕ} (p : V → Fin d → ℝ)
    (hs : ∃ s : Fin d → V, AffineIndependent ℝ (p ∘ s)) :
    Function.Injective (rigidMotionMap p) := by
  intro ab₁ ab₂ h
  have hdiff : rigidMotionMap p (ab₁ - ab₂) = 0 := by
    rw [map_sub, h, sub_self]
  suffices hzero : ab₁ - ab₂ = 0 from sub_eq_zero.mp hzero
  generalize ab₁ - ab₂ = ab at hdiff ⊢
  rcases ab with ⟨⟨A, hA⟩, b⟩
  cases d with
  | zero =>
    apply Prod.ext
    · apply Subtype.ext
      ext i _
      exact Fin.elim0 i
    · funext i
      exact Fin.elim0 i
  | succ k =>
    obtain ⟨s, hs_ind⟩ := hs
    have hpt : ∀ j : Fin (k + 1), A.mulVec (p (s j)) + b = 0 := by
      intro j
      funext i
      exact congrFun hdiff (s j, i)
    let v : Fin k → (Fin (k + 1) → ℝ) := fun j => p (s j.succ) -ᵥ p (s 0)
    have hv_li : LinearIndependent ℝ v := by
      have hli0 :=
        (affineIndependent_iff_linearIndependent_vsub ℝ (p ∘ s) (0 : Fin (k + 1))).mp hs_ind
      refine hli0.comp (fun j : Fin k => ⟨j.succ, Fin.succ_ne_zero j⟩) ?_
      intro j₁ j₂ hj
      exact Fin.succ_injective k (congrArg Subtype.val hj)
    let W : Submodule ℝ (Fin (k + 1) → ℝ) := Submodule.span ℝ (Set.range v)
    have hW_dim : k + 1 ≤ Module.finrank ℝ W + 1 := by
      rw [finrank_span_eq_card_of_linIndep hv_li, Fintype.card_fin]
    have hv_van : ∀ j : Fin k, A.mulVec (v j) = 0 := by
      intro j
      dsimp only [v]
      rw [vsub_eq_sub, mulVec_sub_eq]
      funext i
      have h1i := congrFun (hpt j.succ) i
      have h0i := congrFun (hpt 0) i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1i h0i ⊢
      linarith
    have hW_van : ∀ w ∈ W, A.mulVec w = 0 := by
      intro w hw
      have hw' : w ∈ LinearMap.range (linCombMap v) := by rwa [range_linCombMap v]
      rcases hw' with ⟨c, rfl⟩
      change A.mulVec (∑ j : Fin k, c j • v j) = 0
      have hsum : ∀ s' : Finset (Fin k), A.mulVec (∑ j ∈ s', c j • v j) = 0 := by
        intro s'
        induction s' using Finset.induction_on with
        | empty =>
          funext i
          simp [Matrix.mulVec, dotProduct]
        | @insert j s' hj ih =>
          rw [Finset.sum_insert hj, mulVec_add_eq, mulVec_smul_eq, hv_van j, smul_zero, ih,
            add_zero]
      exact hsum Finset.univ
    have hA_zero : A = 0 := skew_eq_zero_of_vanish_on_codim_one hA W hW_dim hW_van
    have hb_zero : b = 0 := by
      funext i
      have h0i := congrFun (hpt 0) i
      rw [hA_zero] at h0i
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add] at h0i
      exact h0i
    exact Prod.ext (Subtype.ext hA_zero) hb_zero

/-! ### 4–6. Rank deficit and Maxwell sparsity bounds -/

theorem edgeSetRigidityRank_add_deficit_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V))
    (hs : ∃ s : Fin d → V, AffineIndependent ℝ (p ∘ s)) :
    edgeSetRigidityRank p F + (d + 1).choose 2 ≤ d * Fintype.card V := by
  let R : Submodule ℝ (V × Fin d → ℝ) := LinearMap.range (rigidityColMap p F)
  let K : Submodule ℝ (V × Fin d → ℝ) := LinearMap.range (rigidMotionMap p)
  have horth : ∀ r ∈ R, ∀ k ∈ K, ∑ xi : V × Fin d, r xi * k xi = 0 := by
    rintro _ ⟨c, rfl⟩ _ ⟨ab, rfl⟩
    change ∑ xi : V × Fin d, (∑ e : F, c e • rigidityRow p e.1) xi * rigidMotionMap p ab xi = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [rigidMotionMap_orth p ab e.1, mul_zero]
  have hsum := finrank_add_le_of_orth horth
  rw [Fintype.card_prod, Fintype.card_fin] at hsum
  haveI : Module.Finite ℝ (skewSubmodule d) := Module.Finite.equiv (skewEquiv d).symm
  have hK : Module.finrank ℝ K = (d + 1).choose 2 := by
    change Module.finrank ℝ (LinearMap.range (rigidMotionMap p)) = (d + 1).choose 2
    rw [LinearMap.finrank_range_of_inj (rigidMotionMap_injective p hs),
      Module.finrank_prod, finrank_skewSubmodule, Module.finrank_fin_fun ℝ, choose_two_succ]
    omega
  rw [edgeSetRigidityRank_eq_finrank_range p F, ← hK]
  have hmul : Fintype.card V * d = d * Fintype.card V := Nat.mul_comm _ _
  linarith

private lemma exists_affineIndependent_of_generalPosition {V : Type*} {d : ℕ}
    {p : V → Fin d → ℝ} (hp : InGeneralPosition p)
    {X : Finset V} (hX : d ≤ X.card) :
    ∃ s : Fin d → X, AffineIndependent ℝ ((fun x : X => p x.1) ∘ s) := by
  obtain ⟨S, hSX, hScard⟩ := Finset.exists_subset_card_eq hX
  have hS_ind : AffineIndependent ℝ (fun v : S => p v.1) := hp S (by omega)
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  exact ⟨fun i => ⟨(e i).1, hSX (e i).2⟩, hS_ind.comp_embedding e.toEmbedding⟩

theorem edgeSetRigidityRank_add_deficit_le_of_generalPosition
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V))
    (hp : InGeneralPosition p) (hV : d ≤ Fintype.card V) :
    edgeSetRigidityRank p F + (d + 1).choose 2 ≤ d * Fintype.card V := by
  have huniv : d ≤ (Finset.univ : Finset V).card := by simpa using hV
  obtain ⟨s, hs⟩ := exists_affineIndependent_of_generalPosition hp huniv
  exact edgeSetRigidityRank_add_deficit_le p F ⟨fun i => (s i).1, hs⟩

theorem card_le_of_isRigidityIndepAt_of_subset {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V)) (X : Finset V)
    [DecidablePred fun e : Sym2 V => ∀ v ∈ e, v ∈ X]
    (hp : InGeneralPosition p) (hF : IsRigidityIndepAt p F) (hX : d ≤ X.card) :
    (F.filter (fun e => ∀ v ∈ e, v ∈ X)).card + (d + 1).choose 2 ≤ d * X.card := by
  let F_filt : Finset (Sym2 V) := F.filter (fun e => ∀ v ∈ e, v ∈ X)
  change F_filt.card + (d + 1).choose 2 ≤ d * X.card
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hd : d = 0 := by
      simp only [Finset.card_empty] at hX
      omega
    subst hd
    have hfilt_empty : F_filt = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have heF : e ∈ F := (Finset.mem_filter.mp he).1
      classical
      have hg : ∑ t : F, (if t = ⟨e, heF⟩ then (1 : ℝ) else 0) • rigidityRow p t.1 = 0 := by
        funext ⟨_, i⟩
        exact Fin.elim0 i
      have h0 := Fintype.linearIndependent_iff.mp hF
        (fun t : F => if t = ⟨e, heF⟩ then (1 : ℝ) else 0) hg ⟨e, heF⟩
      simp at h0
    rw [hfilt_empty]
    simp only [Finset.card_empty]
    decide
  · classical
    let r : V → X := fun v => if hv : v ∈ X then ⟨v, hv⟩ else ⟨x₀, hx₀⟩
    let pX : X → Fin d → ℝ := fun x => p x.1
    let FX : Finset (Sym2 X) := F_filt.image (Sym2.map r)
    have hleft : ∀ e ∈ F_filt, Sym2.map Subtype.val (Sym2.map r e) = e := by
      intro e
      refine Sym2.ind (fun u v => ?_) e
      intro he
      have hu : u ∈ X := (Finset.mem_filter.mp he).2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ X := (Finset.mem_filter.mp he).2 v (Sym2.mem_mk_right u v)
      change s((r u).1, (r v).1) = s(u, v)
      simp only [r, dif_pos hu, dif_pos hv]
    have hcard_eq : FX.card = F_filt.card := by
      refine Finset.card_image_of_injOn ?_
      intro e₁ he₁ e₂ he₂ h
      have h1 := hleft e₁ he₁
      have h2 := hleft e₂ he₂
      rw [h] at h1
      exact h1.symm.trans h2
    have hval_inj : Function.Injective (Sym2.map (Subtype.val : X → V)) := by
      intro e₁ e₂
      refine Sym2.ind (fun a b => ?_) e₁
      refine Sym2.ind (fun c w => ?_) e₂
      change s(a.1, b.1) = s(c.1, w.1) → s(a, b) = s(c, w)
      simp only [Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hFX_mem : ∀ e' ∈ FX, Sym2.map Subtype.val e' ∈ F := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      rw [hleft e he]
      exact (Finset.mem_filter.mp he).1
    have hrow_mem : ∀ (e' : Sym2 X) (v : V) (hv : v ∈ X) (i : Fin d),
        rigidityRow p (Sym2.map Subtype.val e') (v, i) = rigidityRow pX e' (⟨v, hv⟩, i) := by
      intro e' v hv i
      refine Sym2.ind (fun a b => ?_) e'
      change rigidityRow p s(a.1, b.1) (v, i) = rigidityRow pX s(a, b) (⟨v, hv⟩, i)
      simp only [rigidityRow, Sym2.lift_mk, pX]
      have ha : (v = a.1) ↔ ((⟨v, hv⟩ : X) = a) :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have hb : (v = b.1) ↔ ((⟨v, hv⟩ : X) = b) :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp only [ha, hb]
    have hrow_not_mem : ∀ (e' : Sym2 X) (v : V) (hv : v ∉ X) (i : Fin d),
        rigidityRow p (Sym2.map Subtype.val e') (v, i) = 0 := by
      intro e' v hv i
      refine Sym2.ind (fun a b => ?_) e'
      change rigidityRow p s(a.1, b.1) (v, i) = 0
      simp only [rigidityRow, Sym2.lift_mk]
      have ha : v ≠ a.1 := fun h => hv (h ▸ a.2)
      have hb : v ≠ b.1 := fun h => hv (h ▸ b.2)
      rw [if_neg ha, if_neg hb, add_zero]
    let emb : FX → F := fun e' => ⟨Sym2.map Subtype.val e'.1, hFX_mem e'.1 e'.2⟩
    have hemb_inj : Function.Injective emb := by
      intro e₁ e₂ h
      exact Subtype.ext (hval_inj (congrArg Subtype.val h))
    have hFX_indep : IsRigidityIndepAt pX FX := by
      rw [IsRigidityIndepAt, Fintype.linearIndependent_iff]
      intro g hg
      let G : F → ℝ := fun e => if h : ∃ e' : FX, emb e' = e then g h.choose else 0
      have hG_emb : ∀ e' : FX, G (emb e') = g e' := by
        intro e'
        have hex : ∃ t : FX, emb t = emb e' := ⟨e', rfl⟩
        simp only [G, dif_pos hex]
        exact congrArg g (hemb_inj hex.choose_spec)
      have hG_zero : ∀ e : F, e ∉ Finset.univ.image emb → G e = 0 := by
        intro e he
        have hnex : ¬ ∃ t : FX, emb t = e := by
          rintro ⟨t, rfl⟩
          exact he (Finset.mem_image_of_mem emb (Finset.mem_univ t))
        simp only [G, dif_neg hnex]
      have hsumG : ∑ e : F, G e • rigidityRow p e.1 = 0 := by
        have hred : ∑ e : F, G e • rigidityRow p e.1 =
            ∑ e' : FX, g e' • rigidityRow p (Sym2.map Subtype.val e'.1) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
          · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun e' _ => ?_
            rw [hG_emb e']
          · intro e _ he
            rw [hG_zero e he, zero_smul]
        rw [hred]
        funext ⟨v, i⟩
        rw [Finset.sum_apply, Pi.zero_apply]
        by_cases hv : v ∈ X
        · have hgi := congrFun hg (⟨v, hv⟩, i)
          rw [Finset.sum_apply, Pi.zero_apply] at hgi
          rw [← hgi]
          refine Finset.sum_congr rfl fun e' _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, hrow_mem e'.1 v hv i]
        · refine Finset.sum_eq_zero fun e' _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, hrow_not_mem e'.1 v hv i, mul_zero]
      have hG_all := Fintype.linearIndependent_iff.mp hF G hsumG
      intro e'
      rw [← hG_emb e']
      exact hG_all (emb e')
    have hsX := exists_affineIndependent_of_generalPosition hp hX
    have hbound := edgeSetRigidityRank_add_deficit_le pX FX hsX
    have hrank : edgeSetRigidityRank pX FX = FX.card := by
      rw [edgeSetRigidityRank, finrank_span_eq_card_of_linIndep hFX_indep, Fintype.card_coe]
    rw [hrank, hcard_eq, Fintype.card_coe] at hbound
    exact hbound

end Thomassen
