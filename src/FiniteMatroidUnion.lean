import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Tactic.Linarith

namespace Thomassen

variable {α : Type*} [DecidableEq α]

/-! ### Elementary auxiliary lemmas -/

private lemma exists_nat_min {P : ℕ → Prop} (hP : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  suffices h : ∀ N, ∀ n ≤ N, P n → ∃ k, P k ∧ ∀ m < k, ¬ P m by
    obtain ⟨n, hn⟩ := hP
    exact h n n le_rfl hn
  intro N
  induction N with
  | zero =>
    intro n hn hPn
    rw [Nat.eq_zero_of_le_zero hn] at hPn
    exact ⟨0, hPn, fun _ hm => by omega⟩
  | succ N ih =>
    intro n hn hPn
    by_cases hlt : ∃ m ≤ N, P m
    · obtain ⟨m, hmN, hPm⟩ := hlt
      exact ih m hmN hPm
    · exact ⟨n, hPn, fun m hmn hPm => hlt ⟨m, by omega, hPm⟩⟩

private lemma card_sdiff_add_inter (s t : Finset α) :
    (s \ t).card + (s ∩ t).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    by_cases hx : x ∈ t <;> simp [hx]
  · refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_inter.1 hx2).2

private lemma ofFinset_E_eq {E : Set α} {Indep : Finset α → Prop}
    {h_empty : Indep ∅}
    {h_sub : ∀ ⦃I J : Finset α⦄, Indep J → I ⊆ J → Indep I}
    {h_aug : ∀ ⦃I J : Finset α⦄, Indep I → Indep J → I.card < J.card →
      ∃ e ∈ J, e ∉ I ∧ Indep (insert e I)}
    {h_ground : ∀ ⦃I : Finset α⦄, Indep I → ∀ x ∈ I, x ∈ E} :
    (IndepMatroid.ofFinset E Indep h_empty h_sub h_aug h_ground).matroid.E = E := by
  rfl

private lemma ofFinset_indep_coe {E : Set α} {Indep : Finset α → Prop}
    {h_empty : Indep ∅}
    {h_sub : ∀ ⦃I J : Finset α⦄, Indep J → I ⊆ J → Indep I}
    {h_aug : ∀ ⦃I J : Finset α⦄, Indep I → Indep J → I.card < J.card →
      ∃ e ∈ J, e ∉ I ∧ Indep (insert e I)}
    {h_ground : ∀ ⦃I : Finset α⦄, Indep I → ∀ x ∈ I, x ∈ E}
    (I : Finset α) :
    (IndepMatroid.ofFinset E Indep h_empty h_sub h_aug h_ground).matroid.Indep (I : Set α) ↔
      Indep I := by
  simp [IndepMatroid.ofFinset]
  first
  | exact Iff.rfl
  | exact ⟨fun h => h I Set.Subset.rfl, fun h J hJI => h_sub h (Finset.coe_subset.1 hJI)⟩
  | exact ⟨fun h => h Set.Subset.rfl, fun h hJI => h_sub h (Finset.coe_subset.1 hJI)⟩
  | exact ⟨fun h => h.2 I Set.Subset.rfl,
      fun h => ⟨fun x hx => h_ground h x (Finset.mem_coe.1 hx),
        fun J hJI => h_sub h (Finset.coe_subset.1 hJI)⟩⟩
  | exact ⟨fun h => h.1 I Set.Subset.rfl,
      fun h => ⟨fun J hJI => h_sub h (Finset.coe_subset.1 hJI),
        fun x hx => h_ground h x (Finset.mem_coe.1 hx)⟩⟩
  | exact ⟨fun ⟨J, hJI, hJ⟩ => Finset.coe_inj.1 hJI ▸ hJ, fun h => ⟨I, rfl, h⟩⟩
  | exact ⟨fun ⟨J, hJ, hJI⟩ => Finset.coe_inj.1 hJI ▸ hJ, fun h => ⟨I, h, rfl⟩⟩
  | exact ⟨fun ⟨J, hJI, hJ⟩ => (Finset.coe_inj.1 hJI).symm ▸ hJ, fun h => ⟨I, rfl, h⟩⟩
  | exact ⟨fun ⟨J, hJ, hJI⟩ => (Finset.coe_inj.1 hJI).symm ▸ hJ, fun h => ⟨I, h, rfl⟩⟩
  | exact ⟨fun ⟨_, h⟩ => (by convert h; ext x; simp),
      fun h => ⟨I.finite_toSet, (by convert h; ext x; simp)⟩⟩

private noncomputable def emptyMatroid : Matroid α :=
  (IndepMatroid.ofFinset (∅ : Set α) (fun I : Finset α => I = ∅)
    rfl
    (by
      intro I J hJ hIJ
      rw [hJ] at hIJ
      exact Finset.subset_empty.1 hIJ)
    (by
      intro I J hI hJ hlt
      simp [hI, hJ] at hlt)
    (by
      intro I hI x hx
      simp [hI] at hx)).matroid

private lemma emptyMatroid_E : (emptyMatroid (α := α)).E = ∅ := by
  unfold emptyMatroid
  exact ofFinset_E_eq

private lemma emptyMatroid_indep_iff (I : Finset α) :
    (emptyMatroid (α := α)).Indep (I : Set α) ↔ I = ∅ := by
  unfold emptyMatroid
  exact ofFinset_indep_coe I

/-! ### Closure and finite-basis helpers -/

private lemma closure_subset_closure_of_sub {M : Matroid α} {X Y : Set α}
    (h : X ⊆ M.closure Y) : M.closure X ⊆ M.closure Y := by
  have h1 : M.closure X ⊆ M.closure (M.closure Y) := M.closure_subset_closure h
  rwa [M.closure_closure] at h1

private lemma indep_insert_of_notMem_closure {M : Matroid α} {I : Set α} {e : α}
    (hI : M.Indep I) (heE : e ∈ M.E) (heC : e ∉ M.closure I) :
    M.Indep (insert e I) := by
  rw [hI.insert_indep_iff]
  simp [heE, heC]

private lemma notMem_closure_of_indep_insert {M : Matroid α} {I : Set α} {e : α}
    (hI : M.Indep I) (heI : e ∉ I) (hins : M.Indep (insert e I)) :
    e ∉ M.closure I := by
  rw [hI.insert_indep_iff] at hins
  intro h
  simp [heI, h] at hins

private lemma exists_finset_isBasis' (M : Matroid α) (E : Finset α) :
    ∃ B : Finset α, B ⊆ E ∧ M.Indep (B : Set α) ∧ (B.card : ℕ∞) = M.eRk (E : Set α) := by
  obtain ⟨B, hB⟩ := M.empty_indep.subset_isBasis'_of_subset (Set.empty_subset (E : Set α))
  have hB' : M.IsBasis' B (E : Set α) := by first | exact hB.1 | exact hB.2
  letI : DecidablePred (· ∈ B) := Classical.decPred (· ∈ B)
  let Bf : Finset α := E.filter (· ∈ B)
  have hcoe : (Bf : Set α) = B := by
    ext x
    simp only [Bf, Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => Finset.mem_coe.1 (hB'.subset hx)
  refine ⟨Bf, Finset.filter_subset _ E, ?_, ?_⟩
  · rw [hcoe]
    exact hB'.indep
  · rw [← Set.encard_coe_eq_coe_finsetCard Bf, hcoe, hB'.encard_eq_eRk]

private lemma card_le_card_of_indep_subset_closure {M : Matroid α} {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hAB : (A : Set α) ⊆ M.closure (B : Set α)) :
    A.card ≤ B.card := by
  obtain ⟨C, hCB, -, hCcard⟩ := exists_finset_isBasis' M B
  have h1 : (A.card : ℕ∞) ≤ (C.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard A, hCcard, ← M.eRk_closure_eq (B : Set α)]
    exact hA.encard_le_eRk_of_subset hAB
  have hAC : A.card ≤ C.card := by exact_mod_cast h1
  exact hAC.trans (Finset.card_le_card hCB)

private lemma mem_closure_of_erase_mem {M : Matroid α} {I R : Finset α} {y : α}
    (hI : M.Indep (I : Set α)) (hyE : y ∈ M.E) (hyC : y ∈ M.closure (I : Set α))
    (hR : ∀ x ∈ I, y ∉ M.closure ((I.erase x : Finset α) : Set α) → x ∈ R) :
    y ∈ M.closure ((I ∩ R : Finset α) : Set α) := by
  obtain ⟨n, ⟨K, hKI, hKcard, hyK⟩, hmin⟩ :=
    exists_nat_min (P := fun n => ∃ K : Finset α, K ⊆ I ∧ K.card = n ∧ y ∈ M.closure (K : Set α))
      ⟨I.card, I, Finset.Subset.refl I, rfl, hyC⟩
  have hK : M.Indep (K : Set α) := hI.subset (Finset.coe_subset.2 hKI)
  have hKmin : ∀ x ∈ K, y ∉ M.closure ((K.erase x : Finset α) : Set α) := by
    intro x hx hmem
    have hlt : (K.erase x).card < n := by
      have := Finset.card_erase_lt_of_mem hx
      omega
    exact hmin (K.erase x).card hlt ⟨K.erase x, (Finset.erase_subset x K).trans hKI, rfl, hmem⟩
  have hKIR : K ⊆ I ∩ R := by
    intro x hx
    refine Finset.mem_inter.2 ⟨hKI hx, ?_⟩
    by_contra hxR
    have hyIx : y ∈ M.closure ((I.erase x : Finset α) : Set α) := by
      by_contra hnot
      exact hxR (hR x (hKI hx) hnot)
    have hxE : x ∈ M.E := hK.subset_ground (Finset.mem_coe.2 hx)
    have hKx_ind : M.Indep ((K.erase x : Finset α) : Set α) :=
      hK.subset (Finset.coe_subset.2 (Finset.erase_subset x K))
    have hy_not_C : y ∉ M.closure ((K.erase x : Finset α) : Set α) := hKmin x hx
    have hy_not_Kx : y ∉ K.erase x := fun hyin =>
      hy_not_C (M.subset_closure _ hKx_ind.subset_ground (Finset.mem_coe.2 hyin))
    have hyKx_ind : M.Indep ((insert y (K.erase x) : Finset α) : Set α) := by
      rw [Finset.coe_insert]
      exact indep_insert_of_notMem_closure hKx_ind hyE hy_not_C
    have hx_in_C : x ∈ M.closure ((insert y (K.erase x) : Finset α) : Set α) := by
      by_contra hx_not_C
      have hx_not_yKx : x ∉ insert y (K.erase x) := fun hxin =>
        hx_not_C (M.subset_closure _ hyKx_ind.subset_ground (Finset.mem_coe.2 hxin))
      have hxyKx_ind : M.Indep ((insert x (insert y (K.erase x)) : Finset α) : Set α) := by
        rw [Finset.coe_insert]
        exact indep_insert_of_notMem_closure hyKx_ind hxE hx_not_C
      have hsub : ((insert x (insert y (K.erase x)) : Finset α) : Set α) ⊆
          M.closure (K : Set α) := by
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · exact M.subset_closure _ hK.subset_ground (Finset.mem_coe.2 hx)
        · exact hyK
        · exact M.subset_closure _ hK.subset_ground
            (Finset.mem_coe.2 (Finset.erase_subset x K hz))
      have hle := card_le_card_of_indep_subset_closure hxyKx_ind hsub
      have hcard1 : (insert x (insert y (K.erase x))).card = (K.erase x).card + 2 := by
        simp only [Finset.card_insert_eq_ite, if_neg hx_not_yKx, if_neg hy_not_Kx]
      have hcard2 : (K.erase x).card + 1 = K.card := Finset.card_erase_add_one hx
      omega
    have hIx_ind : M.Indep ((I.erase x : Finset α) : Set α) :=
      hI.subset (Finset.coe_subset.2 (Finset.erase_subset x I))
    have hsubI : ((insert y (K.erase x) : Finset α) : Set α) ⊆
        M.closure ((I.erase x : Finset α) : Set α) := by
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact hyIx
      · have hzI : z ∈ I.erase x :=
          Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hz).1, hKI (Finset.mem_erase.1 hz).2⟩
        exact M.subset_closure _ hIx_ind.subset_ground (Finset.mem_coe.2 hzI)
    have hxIx : x ∈ M.closure ((I.erase x : Finset α) : Set α) :=
      closure_subset_closure_of_sub hsubI hx_in_C
    have hx_not_Ix : x ∉ ((I.erase x : Finset α) : Set α) := fun h =>
      (Finset.mem_erase.1 (Finset.mem_coe.1 h)).1 rfl
    have hinsI : M.Indep (insert x ((I.erase x : Finset α) : Set α)) := by
      rw [← Finset.coe_insert, Finset.insert_erase (hKI hx)]
      exact hI
    exact notMem_closure_of_indep_insert hIx_ind hx_not_Ix hinsI hxIx
  exact M.closure_subset_closure (Finset.coe_subset.2 hKIR) hyK

/-! ### 1. Chordless simultaneous exchange -/

/-- Chordless simultaneous exchange on a single matroid: removing `{x 0, ..., x (m - 1)}` from an
independent finset `I` and adding `{y 0, ..., y (m - 1)}` preserves independence whenever each
`y k` lies outside `M.closure (I.erase (x k))` and there are no forward exchange chords
(`y j ∈ M.closure (I.erase (x k))` for all `j < k < m`). -/
lemma indep_simultaneous_exchange {M : Matroid α} {I : Finset α}
    (hI : M.Indep (I : Set α)) (m : ℕ) (y x : ℕ → α)
    (hyE : ∀ k < m, y k ∈ M.E)
    (hyC_not : ∀ k < m, y k ∉ M.closure ((I.erase (x k) : Finset α) : Set α))
    (hchord : ∀ j k, j < k → k < m → y j ∈ M.closure ((I.erase (x k) : Finset α) : Set α)) :
    M.Indep (((I \ (Finset.range m).image x) ∪ (Finset.range m).image y : Finset α) : Set α) := by
  let I₀ : Finset α := I \ (Finset.range m).image x
  suffices h : ∀ t ≤ m, M.Indep ((I₀ ∪ (Finset.range t).image y : Finset α) : Set α) from
    h m le_rfl
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.image_empty, Finset.union_empty]
    exact hI.subset (Finset.coe_subset.2 Finset.sdiff_subset)
  | succ t ih =>
    intro ht
    have htm : t < m := by omega
    have hKt : M.Indep ((I₀ ∪ (Finset.range t).image y : Finset α) : Set α) := ih (by omega)
    rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert, Finset.coe_insert]
    refine indep_insert_of_notMem_closure hKt (hyE t htm) ?_
    have hIx : M.Indep ((I.erase (x t) : Finset α) : Set α) :=
      hI.subset (Finset.coe_subset.2 (Finset.erase_subset (x t) I))
    have hsub : ((I₀ ∪ (Finset.range t).image y : Finset α) : Set α) ⊆
        M.closure ((I.erase (x t) : Finset α) : Set α) := by
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_union] at hz
      rcases hz with hz | hz
      · rcases Finset.mem_sdiff.1 hz with ⟨hzI, hzX⟩
        have hne : z ≠ x t := fun heq =>
          hzX (Finset.mem_image.2 ⟨t, Finset.mem_range.2 htm, heq.symm⟩)
        exact M.subset_closure _ hIx.subset_ground
          (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hzI⟩))
      · rcases Finset.mem_image.1 hz with ⟨j, hj, rfl⟩
        exact hchord j t (Finset.mem_range.1 hj) htm
    intro hyin
    exact hyC_not t htm (closure_subset_closure_of_sub hsub hyin)

/-- Extension of `indep_simultaneous_exchange` with one additional unpaired element `w` lying in
`M.E \ M.closure I` when all added `y k` lie in `M.closure I`. -/
lemma indep_simultaneous_exchange_insert {M : Matroid α} {I : Finset α}
    (hI : M.Indep (I : Set α)) (m : ℕ) (y x : ℕ → α) (w : α)
    (hyE : ∀ k < m, y k ∈ M.E)
    (hyC : ∀ k < m, y k ∈ M.closure (I : Set α))
    (hyC_not : ∀ k < m, y k ∉ M.closure ((I.erase (x k) : Finset α) : Set α))
    (hchord : ∀ j k, j < k → k < m → y j ∈ M.closure ((I.erase (x k) : Finset α) : Set α))
    (hwE : w ∈ M.E)
    (hwC_not : w ∉ M.closure (I : Set α)) :
    M.Indep
      ((insert w ((I \ (Finset.range m).image x) ∪ (Finset.range m).image y) : Finset α) :
        Set α) := by
  have hK := indep_simultaneous_exchange hI m y x hyE hyC_not hchord
  rw [Finset.coe_insert]
  refine indep_insert_of_notMem_closure hK hwE ?_
  have hsub : (((I \ (Finset.range m).image x) ∪ (Finset.range m).image y : Finset α) : Set α) ⊆
      M.closure (I : Set α) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact M.subset_closure _ hI.subset_ground (Finset.mem_coe.2 (Finset.mem_sdiff.1 hz).1)
    · rcases Finset.mem_image.1 hz with ⟨k, hk, rfl⟩
      exact hyC k (Finset.mem_range.1 hk)
  intro hwin
  exact hwC_not (closure_subset_closure_of_sub hsub hwin)

/-! ### 2. Binary matroid union -/

/-- A finset `I` is independent in the union of `M₁` and `M₂` if it partitions into a disjoint
independent set of `M₁` and independent set of `M₂`. -/
def Union2Indep (M₁ M₂ : Matroid α) (I : Finset α) : Prop :=
  ∃ I₁ I₂ : Finset α, Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = I ∧
    M₁.Indep (I₁ : Set α) ∧ M₂.Indep (I₂ : Set α)

private lemma union2Indep_empty (M₁ M₂ : Matroid α) : Union2Indep M₁ M₂ ∅ := by
  refine ⟨∅, ∅, Finset.disjoint_empty_left ∅, Finset.union_empty ∅, ?_, ?_⟩
  · rw [Finset.coe_empty]
    exact M₁.empty_indep
  · rw [Finset.coe_empty]
    exact M₂.empty_indep

private lemma union2Indep_subset {M₁ M₂ : Matroid α} {I J : Finset α}
    (hJ : Union2Indep M₁ M₂ J) (hIJ : I ⊆ J) : Union2Indep M₁ M₂ I := by
  obtain ⟨J₁, J₂, hdisj, hunion, h1, h2⟩ := hJ
  refine ⟨J₁ ∩ I, J₂ ∩ I,
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left, ?_,
    h1.subset (Finset.coe_subset.2 Finset.inter_subset_left),
    h2.subset (Finset.coe_subset.2 Finset.inter_subset_left)⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro (⟨-, hx⟩ | ⟨-, hx⟩) <;> exact hx
  · intro hx
    have hxJ : x ∈ J₁ ∪ J₂ := by
      rw [hunion]
      exact hIJ hx
    rcases Finset.mem_union.1 hxJ with hx1 | hx2
    · exact Or.inl ⟨hx1, hx⟩
    · exact Or.inr ⟨hx2, hx⟩

private lemma union2Indep_subset_ground {M₁ M₂ : Matroid α} {I : Finset α}
    (hI : Union2Indep M₁ M₂ I) {x : α} (hx : x ∈ I) : x ∈ M₁.E ∪ M₂.E := by
  obtain ⟨I₁, I₂, -, hunion, h1, h2⟩ := hI
  rw [← hunion, Finset.mem_union] at hx
  rcases hx with hx1 | hx2
  · exact Or.inl (h1.subset_ground (Finset.mem_coe.2 hx1))
  · exact Or.inr (h2.subset_ground (Finset.mem_coe.2 hx2))

private def stepRel (M : Matroid α) (I : Finset α) (y x : α) : Prop :=
  y ∈ M.E ∧ y ∉ I ∧ y ∈ M.closure (I : Set α) ∧ x ∈ I ∧
    y ∉ M.closure ((I.erase x : Finset α) : Set α)

private def targetPred (M : Matroid α) (I : Finset α) (z : α) : Prop :=
  z ∈ M.E ∧ z ∉ I ∧ z ∉ M.closure (I : Set α)

private def arc2 (M₁ M₂ : Matroid α) (I₁ I₂ : Finset α) (y x : α) : Prop :=
  stepRel M₁ I₁ y x ∨ stepRel M₂ I₂ y x

private def target2 (M₁ M₂ : Matroid α) (I₁ I₂ : Finset α) (z : α) : Prop :=
  targetPred M₁ I₁ z ∨ targetPred M₂ I₂ z

private lemma range_succ_image_even (z : ℕ → α) (m : ℕ) :
    (Finset.range (m + 1)).image (fun r => z (2 * r)) =
      insert (z 0) ((Finset.range m).image (fun r => z (2 * r + 2))) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨r, hr, rfl⟩
    cases r with
    | zero => exact Or.inl rfl
    | succ s =>
      refine Or.inr ⟨s, by omega, ?_⟩
      congr 1
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · refine ⟨s + 1, by omega, ?_⟩
      congr 1

private lemma swap_disjoint_and_union {I₁ I₂ X₁ X₂ : Finset α} {z0 : α}
    (hdisj : Disjoint I₁ I₂) (hX₁ : X₁ ⊆ I₁) (hX₂ : X₂ ⊆ I₂)
    (hz1 : z0 ∉ I₁) (hz2 : z0 ∉ I₂) :
    Disjoint ((I₁ \ X₁) ∪ insert z0 X₂) ((I₂ \ X₂) ∪ X₁) ∧
      ((I₁ \ X₁) ∪ insert z0 X₂) ∪ ((I₂ \ X₂) ∪ X₁) = insert z0 (I₁ ∪ I₂) := by
  constructor
  · refine Finset.disjoint_left.2 fun a ha1 ha2 => ?_
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert] at ha1 ha2
    rcases ha1 with ⟨h1, hnX1⟩ | rfl | hX2
    · rcases ha2 with ⟨h2, -⟩ | hX1'
      · exact Finset.disjoint_left.1 hdisj h1 h2
      · exact hnX1 hX1'
    · rcases ha2 with ⟨h2, -⟩ | hX1'
      · exact hz2 h2
      · exact hz1 (hX₁ hX1')
    · rcases ha2 with ⟨-, hnX2⟩ | hX1'
      · exact hnX2 hX2
      · exact Finset.disjoint_left.1 hdisj (hX₁ hX1') (hX₂ hX2)
  · ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ((⟨h1, -⟩ | rfl | hX2) | (⟨h2, -⟩ | hX1))
      · exact Or.inr (Or.inl h1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hX₂ hX2))
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (hX₁ hX1))
    · rintro (rfl | h1 | h2)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · by_cases hX1 : a ∈ X₁
        · exact Or.inr (Or.inr hX1)
        · exact Or.inl (Or.inl ⟨h1, hX1⟩)
      · by_cases hX2 : a ∈ X₂
        · exact Or.inl (Or.inr (Or.inr hX2))
        · exact Or.inr (Or.inl ⟨h2, hX2⟩)

private lemma augment_from_shortest_path_step1
    {M₁ M₂ : Matroid α} {I₁ I₂ : Finset α}
    (hdisj : Disjoint I₁ I₂)
    (h1 : M₁.Indep (I₁ : Set α)) (h2 : M₂.Indep (I₂ : Set α))
    {L : ℕ} {z : ℕ → α} (hL : 0 < L)
    (hz0_not1 : z 0 ∉ I₁) (hz0_not2 : z 0 ∉ I₂)
    (hfirst : stepRel M₁ I₁ (z 0) (z 1))
    (hstep : ∀ i < L, arc2 M₁ M₂ I₁ I₂ (z i) (z (i + 1)))
    (htgt : target2 M₁ M₂ I₁ I₂ (z L))
    (hnoshort : ∀ i j, i + 1 < j → j ≤ L → ¬ arc2 M₁ M₂ I₁ I₂ (z i) (z j)) :
    ∃ I₁' I₂' : Finset α, Disjoint I₁' I₂' ∧ I₁' ∪ I₂' = insert (z 0) (I₁ ∪ I₂) ∧
      M₁.Indep (I₁' : Set α) ∧ M₂.Indep (I₂' : Set α) := by
  have halt : ∀ k < L,
      (k % 2 = 0 → stepRel M₁ I₁ (z k) (z (k + 1))) ∧
      (k % 2 = 1 → stepRel M₂ I₂ (z k) (z (k + 1))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => hfirst, fun h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨heven, hodd⟩ := ih (by omega)
      constructor
      · intro hpar
        have hprev := hodd (by omega)
        rcases hstep (k + 1) hk with hs1 | hs2
        · exact hs1
        · exact absurd hprev.2.2.2.1 hs2.2.1
      · intro hpar
        have hprev := heven (by omega)
        rcases hstep (k + 1) hk with hs1 | hs2
        · exact absurd hprev.2.2.2.1 hs1.2.1
        · exact hs2
  have hchord1 : ∀ j k, j < k → 2 * k + 1 ≤ L →
      z (2 * j) ∈ M₁.closure ((I₁.erase (z (2 * k + 1)) : Finset α) : Set α) := by
    intro j k hjk hkL
    have hj := (halt (2 * j) (by omega)).1 (by omega)
    have hk := (halt (2 * k) (by omega)).1 (by omega)
    by_contra hnot
    exact hnoshort (2 * j) (2 * k + 1) (by omega) hkL
      (Or.inl ⟨hj.1, hj.2.1, hj.2.2.1, hk.2.2.2.1, hnot⟩)
  have hchord2 : ∀ j k, j < k → 2 * k + 2 ≤ L →
      z (2 * j + 1) ∈ M₂.closure ((I₂.erase (z (2 * k + 2)) : Finset α) : Set α) := by
    intro j k hjk hkL
    have hj := (halt (2 * j + 1) (by omega)).2 (by omega)
    have hk := (halt (2 * k + 1) (by omega)).2 (by omega)
    by_contra hnot
    exact hnoshort (2 * j + 1) (2 * k + 2) (by omega) hkL
      (Or.inr ⟨hj.1, hj.2.1, hj.2.2.1, hk.2.2.2.1, hnot⟩)
  rcases (show ∃ m, L = 2 * m ∨ L = 2 * m + 1 from ⟨L / 2, by omega⟩) with ⟨m, rfl | rfl⟩
  · let X₁ : Finset α := (Finset.range m).image (fun r => z (2 * r + 1))
    let Y₁ : Finset α := (Finset.range m).image (fun r => z (2 * r))
    let X₂ : Finset α := (Finset.range m).image (fun r => z (2 * r + 2))
    let I₁' : Finset α := insert (z (2 * m)) ((I₁ \ X₁) ∪ Y₁)
    let I₂' : Finset α := (I₂ \ X₂) ∪ X₁
    have hzL_mem2 : z (2 * m) ∈ I₂ := by
      have hmem := ((halt (2 * m - 1) (by omega)).2 (by omega)).2.2.2.1
      rwa [show 2 * m - 1 + 1 = 2 * m by omega] at hmem
    have htgt1 : targetPred M₁ I₁ (z (2 * m)) := by
      rcases htgt with ht1 | ht2
      · exact ht1
      · exact absurd hzL_mem2 ht2.2.1
    have hX₁ : X₁ ⊆ I₁ := by
      intro a ha
      rcases Finset.mem_image.1 ha with ⟨r, hr, rfl⟩
      have hrm := Finset.mem_range.1 hr
      exact ((halt (2 * r) (by omega)).1 (by omega)).2.2.2.1
    have hX₂ : X₂ ⊆ I₂ := by
      intro a ha
      rcases Finset.mem_image.1 ha with ⟨r, hr, rfl⟩
      have hrm := Finset.mem_range.1 hr
      exact ((halt (2 * r + 1) (by omega)).2 (by omega)).2.2.2.1
    have hI₁'_eq : I₁' = (I₁ \ X₁) ∪ insert (z 0) X₂ := by
      have hy_eq : (Finset.range (m + 1)).image (fun r => z (2 * r)) = insert (z (2 * m)) Y₁ := by
        dsimp only [Y₁]
        rw [Finset.range_add_one, Finset.image_insert]
      dsimp only [I₁', X₂]
      rw [← Finset.union_insert, ← hy_eq, range_succ_image_even]
    obtain ⟨hdisj', hunion'⟩ := swap_disjoint_and_union hdisj hX₁ hX₂ hz0_not1 hz0_not2
    refine ⟨I₁', I₂', by rw [hI₁'_eq]; exact hdisj', by rw [hI₁'_eq]; exact hunion', ?_, ?_⟩
    · exact indep_simultaneous_exchange_insert h1 m
        (fun r => z (2 * r)) (fun r => z (2 * r + 1)) (z (2 * m))
        (fun r hr => ((halt (2 * r) (by omega)).1 (by omega)).1)
        (fun r hr => ((halt (2 * r) (by omega)).1 (by omega)).2.2.1)
        (fun r hr => ((halt (2 * r) (by omega)).1 (by omega)).2.2.2.2)
        (fun j k hjk hk => hchord1 j k hjk (by omega))
        htgt1.1 htgt1.2.2
    · exact indep_simultaneous_exchange h2 m
        (fun r => z (2 * r + 1)) (fun r => z (2 * r + 2))
        (fun r hr => ((halt (2 * r + 1) (by omega)).2 (by omega)).1)
        (fun r hr => ((halt (2 * r + 1) (by omega)).2 (by omega)).2.2.2.2)
        (fun j k hjk hk => hchord2 j k hjk (by omega))
  · let X₁ : Finset α := (Finset.range (m + 1)).image (fun r => z (2 * r + 1))
    let Y₁ : Finset α := (Finset.range (m + 1)).image (fun r => z (2 * r))
    let X₂ : Finset α := (Finset.range m).image (fun r => z (2 * r + 2))
    let Y₂ : Finset α := (Finset.range m).image (fun r => z (2 * r + 1))
    let I₁' : Finset α := (I₁ \ X₁) ∪ Y₁
    let I₂' : Finset α := insert (z (2 * m + 1)) ((I₂ \ X₂) ∪ Y₂)
    have hzL_mem1 : z (2 * m + 1) ∈ I₁ :=
      ((halt (2 * m) (by omega)).1 (by omega)).2.2.2.1
    have htgt2 : targetPred M₂ I₂ (z (2 * m + 1)) := by
      rcases htgt with ht1 | ht2
      · exact absurd hzL_mem1 ht1.2.1
      · exact ht2
    have hX₁ : X₁ ⊆ I₁ := by
      intro a ha
      rcases Finset.mem_image.1 ha with ⟨r, hr, rfl⟩
      have hrm := Finset.mem_range.1 hr
      exact ((halt (2 * r) (by omega)).1 (by omega)).2.2.2.1
    have hX₂ : X₂ ⊆ I₂ := by
      intro a ha
      rcases Finset.mem_image.1 ha with ⟨r, hr, rfl⟩
      have hrm := Finset.mem_range.1 hr
      exact ((halt (2 * r + 1) (by omega)).2 (by omega)).2.2.2.1
    have hI₁'_eq : I₁' = (I₁ \ X₁) ∪ insert (z 0) X₂ := by
      dsimp only [I₁', Y₁, X₂]
      rw [range_succ_image_even]
    have hI₂'_eq : I₂' = (I₂ \ X₂) ∪ X₁ := by
      dsimp only [I₂', Y₂, X₁]
      rw [← Finset.union_insert, Finset.range_add_one, Finset.image_insert]
    obtain ⟨hdisj', hunion'⟩ := swap_disjoint_and_union hdisj hX₁ hX₂ hz0_not1 hz0_not2
    refine ⟨I₁', I₂', by rw [hI₁'_eq, hI₂'_eq]; exact hdisj',
      by rw [hI₁'_eq, hI₂'_eq]; exact hunion', ?_, ?_⟩
    · exact indep_simultaneous_exchange h1 (m + 1)
        (fun r => z (2 * r)) (fun r => z (2 * r + 1))
        (fun r hr => ((halt (2 * r) (by omega)).1 (by omega)).1)
        (fun r hr => ((halt (2 * r) (by omega)).1 (by omega)).2.2.2.2)
        (fun j k hjk hk => hchord1 j k hjk (by omega))
    · exact indep_simultaneous_exchange_insert h2 m
        (fun r => z (2 * r + 1)) (fun r => z (2 * r + 2)) (z (2 * m + 1))
        (fun r hr => ((halt (2 * r + 1) (by omega)).2 (by omega)).1)
        (fun r hr => ((halt (2 * r + 1) (by omega)).2 (by omega)).2.2.1)
        (fun r hr => ((halt (2 * r + 1) (by omega)).2 (by omega)).2.2.2.2)
        (fun j k hjk hk => hchord2 j k hjk (by omega))
        htgt2.1 htgt2.2.2

private lemma augment_from_shortest_path
    {M₁ M₂ : Matroid α} {I₁ I₂ : Finset α}
    (hdisj : Disjoint I₁ I₂)
    (h1 : M₁.Indep (I₁ : Set α)) (h2 : M₂.Indep (I₂ : Set α))
    {L : ℕ} {z : ℕ → α}
    (hz0_not1 : z 0 ∉ I₁) (hz0_not2 : z 0 ∉ I₂)
    (hstep : ∀ i < L, arc2 M₁ M₂ I₁ I₂ (z i) (z (i + 1)))
    (htgt : target2 M₁ M₂ I₁ I₂ (z L))
    (hnoshort : ∀ i j, i + 1 < j → j ≤ L → ¬ arc2 M₁ M₂ I₁ I₂ (z i) (z j)) :
    ∃ I₁' I₂' : Finset α, Disjoint I₁' I₂' ∧ I₁' ∪ I₂' = insert (z 0) (I₁ ∪ I₂) ∧
      M₁.Indep (I₁' : Set α) ∧ M₂.Indep (I₂' : Set α) := by
  cases L with
  | zero =>
    rcases htgt with ht1 | ht2
    · refine ⟨insert (z 0) I₁, I₂, Finset.disjoint_insert_left.2 ⟨hz0_not2, hdisj⟩,
        Finset.insert_union _ _ _, ?_, h2⟩
      rw [Finset.coe_insert]
      exact indep_insert_of_notMem_closure h1 ht1.1 ht1.2.2
    · refine ⟨I₁, insert (z 0) I₂, Finset.disjoint_insert_right.2 ⟨hz0_not1, hdisj⟩,
        Finset.union_insert _ _ _, h1, ?_⟩
      rw [Finset.coe_insert]
      exact indep_insert_of_notMem_closure h2 ht2.1 ht2.2.2
  | succ L =>
    rcases hstep 0 (Nat.zero_lt_succ L) with hf1 | hf2
    · exact augment_from_shortest_path_step1 hdisj h1 h2 (Nat.zero_lt_succ L)
        hz0_not1 hz0_not2 hf1 hstep htgt hnoshort
    · obtain ⟨J₂, J₁, hdisj', hunion', h2', h1'⟩ :=
        augment_from_shortest_path_step1 hdisj.symm h2 h1 (Nat.zero_lt_succ L)
          hz0_not2 hz0_not1 hf2
          (fun i hi => Or.symm (hstep i hi))
          (Or.symm htgt)
          (fun i j hij hj h => hnoshort i j hij hj (Or.symm h))
      exact ⟨J₁, J₂, hdisj'.symm,
        by rw [Finset.union_comm J₁ J₂, hunion', Finset.union_comm I₂ I₁], h1', h2'⟩

private lemma union2Indep_aug {M₁ M₂ : Matroid α} {I J : Finset α}
    (hI : Union2Indep M₁ M₂ I) (hJ : Union2Indep M₁ M₂ J) (hcard : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ Union2Indep M₁ M₂ (insert e I) := by
  obtain ⟨I₁, I₂, hIdisj, hIunion, hI1, hI2⟩ := hI
  obtain ⟨J₁, J₂, hJdisj, hJunion, hJ1, hJ2⟩ := hJ
  let HasPath : ℕ → Prop := fun L =>
    ∃ z : ℕ → α, z 0 ∈ J \ I ∧
      (∀ i < L, arc2 M₁ M₂ I₁ I₂ (z i) (z (i + 1))) ∧ target2 M₁ M₂ I₁ I₂ (z L)
  by_cases hex : ∃ L, HasPath L
  · obtain ⟨L, ⟨z, hz0, hstep, htgt⟩, hmin⟩ := exists_nat_min hex
    have hnoshort : ∀ i j, i + 1 < j → j ≤ L → ¬ arc2 M₁ M₂ I₁ I₂ (z i) (z j) := by
      intro i j hij hjL harc
      let d := j - i - 1
      let L' := L - d
      let z' : ℕ → α := fun k => if k ≤ i then z k else z (k + d)
      refine hmin L' (by omega) ⟨z', ?_, ?_, ?_⟩
      · dsimp only [z']
        rw [if_pos (Nat.zero_le i)]
        exact hz0
      · intro k hk
        dsimp only [z']
        by_cases hki : k ≤ i
        · rw [if_pos hki]
          by_cases hk1 : k + 1 ≤ i
          · rw [if_pos hk1]
            exact hstep k (by omega)
          · rw [if_neg hk1, show k + 1 + d = j by omega, show k = i by omega]
            exact harc
        · rw [if_neg hki, if_neg (by omega)]
          have h := hstep (k + d) (by omega)
          rwa [show k + d + 1 = k + 1 + d by omega] at h
      · dsimp only [z']
        rw [if_neg (by omega), show L' + d = L by omega]
        exact htgt
    have hz0J : z 0 ∈ J := (Finset.mem_sdiff.1 hz0).1
    have hz0I : z 0 ∉ I := (Finset.mem_sdiff.1 hz0).2
    have hz0_not1 : z 0 ∉ I₁ := fun h => hz0I (by rw [← hIunion]; exact Finset.mem_union_left I₂ h)
    have hz0_not2 : z 0 ∉ I₂ := fun h => hz0I (by rw [← hIunion]; exact Finset.mem_union_right I₁ h)
    obtain ⟨I₁', I₂', hdisj', hunion', h1', h2'⟩ :=
      augment_from_shortest_path hIdisj hI1 hI2 hz0_not1 hz0_not2 hstep htgt hnoshort
    exact ⟨z 0, hz0J, hz0I, I₁', I₂', hdisj', by rw [hunion', hIunion], h1', h2'⟩
  · let Reach : α → Prop := fun a =>
      ∃ (L : ℕ) (z : ℕ → α), z 0 ∈ J \ I ∧
        (∀ i < L, arc2 M₁ M₂ I₁ I₂ (z i) (z (i + 1))) ∧ z L = a
    letI : DecidablePred Reach := Classical.decPred Reach
    let R : Finset α := (I ∪ J).filter Reach
    have hJI_R : J \ I ⊆ R := by
      intro s hs
      refine Finset.mem_filter.2 ⟨Finset.mem_union_right I (Finset.mem_sdiff.1 hs).1, ?_⟩
      exact ⟨0, fun _ => s, hs, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
    have hR_closed : ∀ y x, y ∈ R → arc2 M₁ M₂ I₁ I₂ y x → x ∈ R := by
      intro y x hyR harc
      obtain ⟨L, z, hz0, hstep, hzL⟩ := (Finset.mem_filter.1 hyR).2
      have hxI : x ∈ I := by
        rw [← hIunion, Finset.mem_union]
        rcases harc with hs1 | hs2
        · exact Or.inl hs1.2.2.2.1
        · exact Or.inr hs2.2.2.2.1
      refine Finset.mem_filter.2 ⟨Finset.mem_union_left J hxI, L + 1,
        fun k => if k ≤ L then z k else x, ?_, ?_, ?_⟩
      · dsimp only
        rw [if_pos (Nat.zero_le L)]
        exact hz0
      · intro i hi
        by_cases hiL : i < L
        · dsimp only
          rw [if_pos (by omega), if_pos (by omega)]
          exact hstep i hiL
        · dsimp only
          rw [if_pos (by omega), if_neg (by omega), show i = L by omega, hzL]
          exact harc
      · exact if_neg (by omega)
    have hR_not_tgt : ∀ y ∈ R, ¬ target2 M₁ M₂ I₁ I₂ y := by
      intro y hyR htgt
      obtain ⟨L, z, hz0, hstep, hzL⟩ := (Finset.mem_filter.1 hyR).2
      exact hex ⟨L, z, hz0, hstep, by rw [hzL]; exact htgt⟩
    have hclosure1 : ∀ y ∈ R, y ∈ M₁.E → y ∈ M₁.closure ((I₁ ∩ R : Finset α) : Set α) := by
      intro y hyR hyE
      by_cases hyI1 : y ∈ I₁
      · have hsub : M₁.Indep ((I₁ ∩ R : Finset α) : Set α) :=
          hI1.subset (Finset.coe_subset.2 Finset.inter_subset_left)
        exact M₁.subset_closure _ hsub.subset_ground
          (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hyI1, hyR⟩))
      · have hyC : y ∈ M₁.closure (I₁ : Set α) := by
          by_contra hnot
          exact hR_not_tgt y hyR (Or.inl ⟨hyE, hyI1, hnot⟩)
        exact mem_closure_of_erase_mem hI1 hyE hyC fun x hxI1 hxnot =>
          hR_closed y x hyR (Or.inl ⟨hyE, hyI1, hyC, hxI1, hxnot⟩)
    have hclosure2 : ∀ y ∈ R, y ∈ M₂.E → y ∈ M₂.closure ((I₂ ∩ R : Finset α) : Set α) := by
      intro y hyR hyE
      by_cases hyI2 : y ∈ I₂
      · have hsub : M₂.Indep ((I₂ ∩ R : Finset α) : Set α) :=
          hI2.subset (Finset.coe_subset.2 Finset.inter_subset_left)
        exact M₂.subset_closure _ hsub.subset_ground
          (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hyI2, hyR⟩))
      · have hyC : y ∈ M₂.closure (I₂ : Set α) := by
          by_contra hnot
          exact hR_not_tgt y hyR (Or.inr ⟨hyE, hyI2, hnot⟩)
        exact mem_closure_of_erase_mem hI2 hyE hyC fun x hxI2 hxnot =>
          hR_closed y x hyR (Or.inr ⟨hyE, hyI2, hyC, hxI2, hxnot⟩)
    have hJ1_le : (J₁ ∩ R).card ≤ (I₁ ∩ R).card := by
      refine card_le_card_of_indep_subset_closure
        (hJ1.subset (Finset.coe_subset.2 Finset.inter_subset_left)) ?_
      intro y hy
      rcases Finset.mem_inter.1 (Finset.mem_coe.1 hy) with ⟨hyJ1, hyR⟩
      exact hclosure1 y hyR (hJ1.subset_ground (Finset.mem_coe.2 hyJ1))
    have hJ2_le : (J₂ ∩ R).card ≤ (I₂ ∩ R).card := by
      refine card_le_card_of_indep_subset_closure
        (hJ2.subset (Finset.coe_subset.2 Finset.inter_subset_left)) ?_
      intro y hy
      rcases Finset.mem_inter.1 (Finset.mem_coe.1 hy) with ⟨hyJ2, hyR⟩
      exact hclosure2 y hyR (hJ2.subset_ground (Finset.mem_coe.2 hyJ2))
    have hJR_card : (J ∩ R).card = (J₁ ∩ R).card + (J₂ ∩ R).card := by
      rw [← hJunion, Finset.union_inter_distrib_right]
      exact Finset.card_union_of_disjoint
        (hJdisj.mono Finset.inter_subset_left Finset.inter_subset_left)
    have hIR_card : (I ∩ R).card = (I₁ ∩ R).card + (I₂ ∩ R).card := by
      rw [← hIunion, Finset.union_inter_distrib_right]
      exact Finset.card_union_of_disjoint
        (hIdisj.mono Finset.inter_subset_left Finset.inter_subset_left)
    have hJsR_le : (J \ R).card ≤ (I \ R).card := by
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_sdiff.1 hx with ⟨hxJ, hxR⟩
      refine Finset.mem_sdiff.2 ⟨?_, hxR⟩
      by_contra hxI
      exact hxR (hJI_R (Finset.mem_sdiff.2 ⟨hxJ, hxI⟩))
    have hJsplit := card_sdiff_add_inter J R
    have hIsplit := card_sdiff_add_inter I R
    omega

/-! ### 3. Matroid union constructions and rank consequences -/

/-- The binary Edmonds–Fulkerson union of two matroids. -/
noncomputable def matroidUnion2 (M₁ M₂ : Matroid α) : Matroid α :=
  (IndepMatroid.ofFinset (M₁.E ∪ M₂.E) (Union2Indep M₁ M₂)
    (union2Indep_empty M₁ M₂)
    (by intro _ _ hJ hIJ; exact union2Indep_subset hJ hIJ)
    (by intro _ _ hI hJ hcard; exact union2Indep_aug hI hJ hcard)
    (by intro _ hI _ hx; exact union2Indep_subset_ground hI hx)).matroid

theorem matroidUnion2_E (M₁ M₂ : Matroid α) :
    (matroidUnion2 M₁ M₂).E = M₁.E ∪ M₂.E := by
  unfold matroidUnion2
  exact ofFinset_E_eq

theorem matroidUnion2_indep_iff (M₁ M₂ : Matroid α) (I : Finset α) :
    (matroidUnion2 M₁ M₂).Indep (I : Set α) ↔ Union2Indep M₁ M₂ I := by
  unfold matroidUnion2
  exact ofFinset_indep_coe I

theorem matroidUnion2_eRk_le (M₁ M₂ : Matroid α) (E : Finset α) :
    (matroidUnion2 M₁ M₂).eRk (E : Set α) ≤ M₁.eRk (E : Set α) + M₂.eRk (E : Set α) := by
  obtain ⟨B, hBE, hBind, hBcard⟩ := exists_finset_isBasis' (matroidUnion2 M₁ M₂) E
  obtain ⟨I₁, I₂, hdisj, hunion, h1, h2⟩ := (matroidUnion2_indep_iff M₁ M₂ B).1 hBind
  have hI1E : I₁ ⊆ E := fun x hx =>
    hBE (by rw [← hunion]; exact Finset.mem_union_left I₂ hx)
  have hI2E : I₂ ⊆ E := fun x hx =>
    hBE (by rw [← hunion]; exact Finset.mem_union_right I₁ hx)
  have he1 : (I₁.card : ℕ∞) ≤ M₁.eRk (E : Set α) := by
    rw [← Set.encard_coe_eq_coe_finsetCard I₁]
    exact h1.encard_le_eRk_of_subset (Finset.coe_subset.2 hI1E)
  have he2 : (I₂.card : ℕ∞) ≤ M₂.eRk (E : Set α) := by
    rw [← Set.encard_coe_eq_coe_finsetCard I₂]
    exact h2.encard_le_eRk_of_subset (Finset.coe_subset.2 hI2E)
  rw [← hBcard, ← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  exact add_le_add he1 he2

/-- The Edmonds–Fulkerson union of a finite family of matroids indexed by `Fin t`. -/
noncomputable def matroidFinUnion : ∀ {t : ℕ}, (Fin t → Matroid α) → Matroid α
  | 0, _ => emptyMatroid
  | _ + 1, M => matroidUnion2 (M 0) (matroidFinUnion (fun i => M i.succ))

theorem matroidFinUnion_E {t : ℕ} (M : Fin t → Matroid α) :
    (matroidFinUnion M).E = ⋃ i : Fin t, (M i).E := by
  induction t with
  | zero =>
    rw [matroidFinUnion, emptyMatroid_E]
    ext x
    simp only [Set.mem_empty_iff_false, Set.mem_iUnion, false_iff, not_exists]
    exact fun i => i.elim0
  | succ t ih =>
    rw [matroidFinUnion, matroidUnion2_E, ih]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ j => exact Or.inr ⟨j, hi⟩

theorem matroidFinUnion_indep_iff {t : ℕ} (M : Fin t → Matroid α) (I : Finset α) :
    (matroidFinUnion M).Indep (I : Set α) ↔
      ∃ f : Fin t → Finset α, Pairwise (Function.onFun Disjoint f) ∧
        Finset.univ.biUnion f = I ∧ ∀ i, (M i).Indep (f i : Set α) := by
  induction t generalizing I with
  | zero =>
    rw [matroidFinUnion, emptyMatroid_indep_iff]
    constructor
    · rintro rfl
      refine ⟨Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
      exact fun i _ => i.elim0
    · rintro ⟨f, -, rfl, -⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
      exact fun i _ => i.elim0
  | succ t ih =>
    rw [matroidFinUnion, matroidUnion2_indep_iff]
    constructor
    · rintro ⟨I₀, I₁, hdisj, hunion, h0, h1⟩
      obtain ⟨g, hg_disj, hg_union, hg_ind⟩ := (ih (fun i => M i.succ) I₁).1 h1
      let f : Fin (t + 1) → Finset α := Fin.cases I₀ g
      refine ⟨f, ?_, ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j =>
            change Disjoint I₀ (g j)
            exact hdisj.mono_right fun x hx => by
              rw [← hg_union]
              exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hx⟩
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            change Disjoint (g i) I₀
            exact hdisj.symm.mono_left fun x hx => by
              rw [← hg_union]
              exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩
          | succ j =>
            change Disjoint (g i) (g j)
            exact hg_disj fun h => hij (congrArg Fin.succ h)
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        rw [← hunion, Finset.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact Or.inl hi
          | succ j =>
            refine Or.inr ?_
            rw [← hg_union]
            exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hi⟩
        · rintro (hx | hx)
          · exact ⟨0, hx⟩
          · rw [← hg_union, Finset.mem_biUnion] at hx
            rcases hx with ⟨j, -, hj⟩
            exact ⟨j.succ, hj⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact hg_ind j
    · rintro ⟨f, hf_disj, hf_union, hf_ind⟩
      let g : Fin t → Finset α := fun i => f i.succ
      refine ⟨f 0, Finset.univ.biUnion g, ?_, ?_, hf_ind 0, ?_⟩
      · refine Finset.disjoint_left.2 fun x hx0 hx1 => ?_
        rcases Finset.mem_biUnion.1 hx1 with ⟨j, -, hxj⟩
        exact Finset.disjoint_left.1 (hf_disj (Fin.succ_ne_zero j).symm) hx0 hxj
      · ext x
        rw [← hf_union]
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, g]
        constructor
        · rintro (hx | ⟨j, hj⟩)
          · exact ⟨0, hx⟩
          · exact ⟨j.succ, hj⟩
        · rintro ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact Or.inl hi
          | succ j => exact Or.inr ⟨j, hi⟩
      · exact (ih (fun i => M i.succ) (Finset.univ.biUnion g)).2
          ⟨g, fun i j hij => hf_disj fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h))),
            rfl, fun i => hf_ind i.succ⟩

/-- The union of `t` copies of a single matroid `M`. -/
noncomputable def matroidCopyUnion (M : Matroid α) (t : ℕ) : Matroid α :=
  matroidFinUnion (fun _ : Fin t => M)

theorem matroidCopyUnion_E (M : Matroid α) (t : ℕ) :
    (matroidCopyUnion M t).E = if t = 0 then ∅ else M.E := by
  cases t with
  | zero =>
    rw [if_pos rfl, matroidCopyUnion, matroidFinUnion, emptyMatroid_E]
  | succ t =>
    rw [if_neg (Nat.succ_ne_zero t), matroidCopyUnion, matroidFinUnion_E]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

theorem matroidCopyUnion_indep_iff (M : Matroid α) (t : ℕ) (I : Finset α) :
    (matroidCopyUnion M t).Indep (I : Set α) ↔
      ∃ f : Fin t → Finset α, Pairwise (Function.onFun Disjoint f) ∧
        Finset.univ.biUnion f = I ∧ ∀ i, M.Indep (f i : Set α) :=
  matroidFinUnion_indep_iff (fun _ : Fin t => M) I

theorem matroidCopyUnion_eRk_le (M : Matroid α) (t : ℕ) (E : Finset α) :
    (matroidCopyUnion M t).eRk (E : Set α) ≤ (t : ℕ∞) * M.eRk (E : Set α) := by
  induction t with
  | zero =>
    obtain ⟨B, -, hBind, hBcard⟩ := exists_finset_isBasis' (matroidCopyUnion M 0) E
    have hBempty : B = ∅ := (emptyMatroid_indep_iff B).1 hBind
    rw [← hBcard, hBempty]
    simp
  | succ t ih =>
    change (matroidUnion2 M (matroidCopyUnion M t)).eRk (E : Set α) ≤ _
    have h1 := matroidUnion2_eRk_le M (matroidCopyUnion M t) E
    have h2 : M.eRk (E : Set α) + (matroidCopyUnion M t).eRk (E : Set α) ≤
        M.eRk (E : Set α) + (t : ℕ∞) * M.eRk (E : Set α) :=
      add_le_add le_rfl ih
    have h3 : M.eRk (E : Set α) + (t : ℕ∞) * M.eRk (E : Set α) =
        ((t + 1 : ℕ) : ℕ∞) * M.eRk (E : Set α) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (h1.trans h2).trans_eq h3

theorem matroidCopyUnion_exists_disjoint_of_eRk {M : Matroid α} {t : ℕ} {E : Finset α} {r : ℕ}
    (hr : (r : ℕ∞) ≤ (matroidCopyUnion M t).eRk (E : Set α)) :
    ∃ f : Fin t → Finset α, (∀ i, f i ⊆ E) ∧ Pairwise (Function.onFun Disjoint f) ∧
      (∀ i, M.Indep (f i : Set α)) ∧ ∑ i, (f i).card = r := by
  obtain ⟨B, hBE, hBind, hBcard⟩ := exists_finset_isBasis' (matroidCopyUnion M t) E
  rw [← hBcard] at hr
  have hr_le : r ≤ B.card := by exact_mod_cast hr
  obtain ⟨I, hIB, hIcard⟩ := Finset.exists_subset_card_eq hr_le
  have hIind : (matroidCopyUnion M t).Indep (I : Set α) :=
    hBind.subset (Finset.coe_subset.2 hIB)
  obtain ⟨f, hf_disj, hf_union, hf_ind⟩ := (matroidCopyUnion_indep_iff M t I).1 hIind
  refine ⟨f, ?_, hf_disj, hf_ind, ?_⟩
  · intro i x hx
    exact hBE (hIB (by rw [← hf_union]; exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩))
  · have hsum : (Finset.univ.biUnion f).card = ∑ i : Fin t, (f i).card :=
      Finset.card_biUnion fun i _ j _ hij => hf_disj hij
    rw [hf_union, hIcard] at hsum
    exact hsum.symm

theorem matroidCopyUnion_full_rank_each_eq {M : Matroid α} {t : ℕ} {E : Finset α} {b : ℕ}
    (hb : M.eRk (E : Set α) ≤ (b : ℕ∞))
    (hr : (t * b : ℕ∞) ≤ (matroidCopyUnion M t).eRk (E : Set α)) :
    ∃ f : Fin t → Finset α, (∀ i, f i ⊆ E) ∧ Pairwise (Function.onFun Disjoint f) ∧
      (∀ i, M.Indep (f i : Set α) ∧ (f i).card = b) := by
  have hr' : ((t * b : ℕ) : ℕ∞) ≤ (matroidCopyUnion M t).eRk (E : Set α) := by
    simpa [Nat.cast_mul] using hr
  obtain ⟨f, hf_sub, hf_disj, hf_ind, hf_sum⟩ :=
    matroidCopyUnion_exists_disjoint_of_eRk hr'
  have hle : ∀ i, (f i).card ≤ b := by
    intro i
    have h1 : ((f i).card : ℕ∞) ≤ (b : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard (f i)]
      exact ((hf_ind i).encard_le_eRk_of_subset (Finset.coe_subset.2 (hf_sub i))).trans hb
    exact_mod_cast h1
  refine ⟨f, hf_sub, hf_disj, fun i => ⟨hf_ind i, ?_⟩⟩
  by_contra hne
  have hsplit : (f i).card + ∑ j ∈ Finset.univ.erase i, (f j).card =
      ∑ j : Fin t, (f j).card :=
    Finset.add_sum_erase Finset.univ (fun j => (f j).card) (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, (f j).card ≤
      (Finset.univ.erase i).card * b := by
    have haux : ∀ s : Finset (Fin t), ∑ j ∈ s, (f j).card ≤ s.card * b := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
      have ha_le := hle a
      omega
    exact haux (Finset.univ.erase i)
  have hcard_erase : (Finset.univ.erase i).card + 1 = t := by
    have h := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have htot : b + (Finset.univ.erase i).card * b = t * b := by
    have h := congrArg (fun k => k * b) hcard_erase
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  have hli := hle i
  omega

end Thomassen
