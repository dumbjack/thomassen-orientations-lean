import MainReduction
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Thomassen

/-! ### 1. Arithmetic helpers and the explicit partition of `Fin n` -/

private theorem card_interval_fin {n a len : ℕ} (h : a + len ≤ n) :
    (Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < a + len).card = len := by
  have heq : (Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < a + len).card =
      (Finset.range len).card := by
    symm
    refine Finset.card_bij
      (fun k hk => (⟨a + k, by have := Finset.mem_range.mp hk; omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k hk
      have hk' : k < len := Finset.mem_range.mp hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk' a⟩
    · intro k₁ _ k₂ _ heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨hx1, hx2⟩
      refine ⟨x.val - a, Finset.mem_range.mpr (by omega), ?_⟩
      apply Fin.ext
      dsimp only
      omega
  rwa [Finset.card_range] at heq

private theorem div_eq_of_mem_interval {x q d : ℕ} (h1 : q * d ≤ x) (h2 : x < (q + 1) * d) :
    x / d = q := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at h2
    · exact hd
  have h2' : x < d * (q + 1) := by rwa [mul_comm]
  have hle : q ≤ x / d := (Nat.le_div_iff_mul_le hd).mpr h1
  have hlt : x / d < q + 1 := Nat.div_lt_of_lt_mul h2'
  omega

private theorem blockA_upper_le {n t d : ℕ} (hn : 2 * t * d ≤ n) (i : Fin t) :
    2 * i.val * d + d ≤ n := by
  have hi := i.isLt
  have h1 : (2 * i.val + 1) * d ≤ 2 * t * d := Nat.mul_le_mul_right d (by omega)
  have h2 : (2 * i.val + 1) * d = 2 * i.val * d + d := by ring
  omega

private theorem blockB_upper_le {n t d : ℕ} (hn : 2 * t * d ≤ n) (i : Fin t) :
    (2 * i.val + 1) * d + d ≤ n := by
  have hi := i.isLt
  have h1 : (2 * i.val + 2) * d ≤ 2 * t * d := Nat.mul_le_mul_right d (by omega)
  have h2 : (2 * i.val + 2) * d = (2 * i.val + 1) * d + d := by ring
  omega

/-- The `i`-th `A`-block `[2 i d, (2 i + 1) d)` inside `Fin n`. -/
def blockA (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) : Finset (Fin n) :=
  Finset.univ.filter fun x => 2 * i.val * d ≤ x.val ∧ x.val < (2 * i.val + 1) * d

/-- The `i`-th `B`-block `[(2 i + 1) d, (2 i + 2) d)` inside `Fin n`. -/
def blockB (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) : Finset (Fin n) :=
  Finset.univ.filter fun x => (2 * i.val + 1) * d ≤ x.val ∧ x.val < (2 * i.val + 2) * d

/-- The remainder block `[2 t d, n)` inside `Fin n`. -/
def blockR (n t d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => 2 * t * d ≤ x.val

@[simp]
theorem mem_blockA (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) (x : Fin n) :
    x ∈ blockA n d i ↔ 2 * i.val * d ≤ x.val ∧ x.val < (2 * i.val + 1) * d := by
  simp only [blockA, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem mem_blockB (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) (x : Fin n) :
    x ∈ blockB n d i ↔ (2 * i.val + 1) * d ≤ x.val ∧ x.val < (2 * i.val + 2) * d := by
  simp only [blockB, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem mem_blockR (n t d : ℕ) (x : Fin n) :
    x ∈ blockR n t d ↔ 2 * t * d ≤ x.val := by
  simp only [blockR, Finset.mem_filter, Finset.mem_univ, true_and]

theorem card_blockA {n t d : ℕ} (hn : 2 * t * d ≤ n) (i : Fin t) :
    (blockA n d i).card = d := by
  have hstep : (2 * i.val + 1) * d = 2 * i.val * d + d := by ring
  simp only [blockA, hstep]
  exact card_interval_fin (blockA_upper_le hn i)

theorem card_blockB {n t d : ℕ} (hn : 2 * t * d ≤ n) (i : Fin t) :
    (blockB n d i).card = d := by
  have hstep : (2 * i.val + 2) * d = (2 * i.val + 1) * d + d := by ring
  simp only [blockB, hstep]
  exact card_interval_fin (blockB_upper_le hn i)

theorem disjoint_blockA_blockA (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t} (hij : i ≠ j) :
    Disjoint (blockA n d i) (blockA n d j) := by
  refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
  rcases (mem_blockA n d i x).mp hxi with ⟨hi1, hi2⟩
  rcases (mem_blockA n d j x).mp hxj with ⟨hj1, hj2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : (2 * i.val + 1) * d ≤ 2 * j.val * d := Nat.mul_le_mul_right d (by omega)
    omega
  · have hle : (2 * j.val + 1) * d ≤ 2 * i.val * d := Nat.mul_le_mul_right d (by omega)
    omega

theorem disjoint_blockB_blockB (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t} (hij : i ≠ j) :
    Disjoint (blockB n d i) (blockB n d j) := by
  refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
  rcases (mem_blockB n d i x).mp hxi with ⟨hi1, hi2⟩
  rcases (mem_blockB n d j x).mp hxj with ⟨hj1, hj2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : (2 * i.val + 2) * d ≤ (2 * j.val + 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  · have hle : (2 * j.val + 2) * d ≤ (2 * i.val + 1) * d := Nat.mul_le_mul_right d (by omega)
    omega

theorem disjoint_blockA_blockB (n : ℕ) {t : ℕ} (d : ℕ) (i j : Fin t) :
    Disjoint (blockA n d i) (blockB n d j) := by
  refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
  rcases (mem_blockA n d i x).mp hxi with ⟨hi1, hi2⟩
  rcases (mem_blockB n d j x).mp hxj with ⟨hj1, hj2⟩
  by_cases hij : i.val ≤ j.val
  · have hle : (2 * i.val + 1) * d ≤ (2 * j.val + 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  · have hle : (2 * j.val + 2) * d ≤ 2 * i.val * d := Nat.mul_le_mul_right d (by omega)
    omega

theorem disjoint_blockA_blockR (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) :
    Disjoint (blockA n d i) (blockR n t d) := by
  refine Finset.disjoint_left.mpr fun x hxi hxR => ?_
  rcases (mem_blockA n d i x).mp hxi with ⟨_, hi2⟩
  have hR := (mem_blockR n t d x).mp hxR
  have hi := i.isLt
  have hle : (2 * i.val + 1) * d ≤ 2 * t * d := Nat.mul_le_mul_right d (by omega)
  omega

theorem disjoint_blockB_blockR (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) :
    Disjoint (blockB n d i) (blockR n t d) := by
  refine Finset.disjoint_left.mpr fun x hxi hxR => ?_
  rcases (mem_blockB n d i x).mp hxi with ⟨_, hi2⟩
  have hR := (mem_blockR n t d x).mp hxR
  have hi := i.isLt
  have hle : (2 * i.val + 2) * d ≤ 2 * t * d := Nat.mul_le_mul_right d (by omega)
  omega

theorem mem_partition (n t d : ℕ) (x : Fin n) :
    (∃ j : Fin t, x ∈ blockA n d j) ∨ (∃ j : Fin t, x ∈ blockB n d j) ∨ x ∈ blockR n t d := by
  by_cases hx : x.val < 2 * t * d
  · have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp at hx
      · exact hd
    set q := x.val / d
    have hq_lt : q < 2 * t := Nat.div_lt_of_lt_mul (by
      have : 2 * t * d = d * (2 * t) := by ring
      omega)
    have hdm : d * q + x.val % d = x.val := Nat.div_add_mod x.val d
    have hmod_lt : x.val % d < d := Nat.mod_lt x.val hd
    have hmc : d * q = q * d := mul_comm d q
    have hlo : q * d ≤ x.val := by omega
    have hhi : x.val < (q + 1) * d := by
      have : (q + 1) * d = q * d + d := by ring
      omega
    let j : Fin t := ⟨q / 2, by omega⟩
    by_cases hpar : q % 2 = 0
    · left
      refine ⟨j, (mem_blockA n d j x).mpr ?_⟩
      have hqeq : q = 2 * j.val := by dsimp only [j]; omega
      rw [← hqeq]
      exact ⟨hlo, hhi⟩
    · right; left
      refine ⟨j, (mem_blockB n d j x).mpr ?_⟩
      have hqeq : q = 2 * j.val + 1 := by dsimp only [j]; omega
      have hqeq1 : q + 1 = 2 * j.val + 2 := by dsimp only [j]; omega
      rw [← hqeq, ← hqeq1]
      exact ⟨hlo, hhi⟩
  · right; right
    exact (mem_blockR n t d x).mpr (by omega)

theorem blocks_cover_univ (n t d : ℕ) :
    (Finset.univ.biUnion fun i : Fin t => blockA n d i) ∪
      (Finset.univ.biUnion fun i : Fin t => blockB n d i) ∪
      blockR n t d = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  rcases mem_partition n t d x with ⟨j, hj⟩ | ⟨j, hj⟩ | hR
  · exact Or.inl (Or.inl ⟨j, hj⟩)
  · exact Or.inl (Or.inr ⟨j, hj⟩)
  · exact Or.inr hR

/-! ### 2–3. Directed backward-neighbor map, vertex ordering, and packing graphs -/

/-- Directed backward-neighbor set of `x` in the `i`-th Henneberg-0-extension graph. -/
def packParents (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) (x : Fin n) : Finset (Fin n) :=
  if x.val < 2 * t * d then
    let q := x.val / d
    let j := q / 2
    if q % 2 = 0 then
      if j = i.val then
        (blockA n d i).filter fun y => y.val < x.val
      else if i.val < j then
        blockA n d i
      else
        blockB n d i
    else
      if j = i.val then
        blockA n d i
      else if i.val < j then
        blockB n d i
      else
        blockA n d i
  else
    blockA n d i

theorem packParents_of_mem_blockA_self (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) {x : Fin n}
    (hx : x ∈ blockA n d i) :
    packParents n d i x = (blockA n d i).filter fun y => y.val < x.val := by
  rcases (mem_blockA n d i x).mp hx with ⟨h1, h2⟩
  have hi := i.isLt
  have hlt : x.val < 2 * t * d := by
    have hle : (2 * i.val + 1) * d ≤ 2 * t * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hq : x.val / d = 2 * i.val := div_eq_of_mem_interval h1 h2
  simp only [packParents, if_pos hlt]
  rw [hq, show 2 * i.val % 2 = 0 by omega, if_pos rfl,
    show 2 * i.val / 2 = i.val by omega, if_pos rfl]

theorem packParents_of_mem_blockB_self (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) {x : Fin n}
    (hx : x ∈ blockB n d i) :
    packParents n d i x = blockA n d i := by
  rcases (mem_blockB n d i x).mp hx with ⟨h1, h2⟩
  have hi := i.isLt
  have hlt : x.val < 2 * t * d := by
    have hle : (2 * i.val + 2) * d ≤ 2 * t * d := Nat.mul_le_mul_right d (by omega)
    omega
  have h2' : x.val < (2 * i.val + 1 + 1) * d := by
    rwa [show 2 * i.val + 1 + 1 = 2 * i.val + 2 by omega]
  have hq : x.val / d = 2 * i.val + 1 := div_eq_of_mem_interval h1 h2'
  simp only [packParents, if_pos hlt]
  rw [hq, show (2 * i.val + 1) % 2 = 1 by omega, if_neg (by omega),
    show (2 * i.val + 1) / 2 = i.val by omega, if_pos rfl]

theorem packParents_of_mem_blockA_of_ne (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t} (hji : j ≠ i)
    {x : Fin n} (hx : x ∈ blockA n d j) :
    packParents n d i x = if i.val < j.val then blockA n d i else blockB n d i := by
  rcases (mem_blockA n d j x).mp hx with ⟨h1, h2⟩
  have hj := j.isLt
  have hlt : x.val < 2 * t * d := by
    have hle : (2 * j.val + 1) * d ≤ 2 * t * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hq : x.val / d = 2 * j.val := div_eq_of_mem_interval h1 h2
  have hjne : j.val ≠ i.val := Fin.val_ne_of_ne hji
  simp only [packParents, if_pos hlt]
  rw [hq, show 2 * j.val % 2 = 0 by omega, if_pos rfl,
    show 2 * j.val / 2 = j.val by omega, if_neg hjne]

theorem packParents_of_mem_blockA_of_lt (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t}
    (hij : i.val < j.val) {x : Fin n} (hx : x ∈ blockA n d j) :
    packParents n d i x = blockA n d i := by
  rw [packParents_of_mem_blockA_of_ne n d (fun h => by subst h; omega) hx, if_pos hij]

theorem packParents_of_mem_blockA_of_gt (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t}
    (hji : j.val < i.val) {x : Fin n} (hx : x ∈ blockA n d j) :
    packParents n d i x = blockB n d i := by
  rw [packParents_of_mem_blockA_of_ne n d (fun h => by subst h; omega) hx, if_neg (by omega)]

theorem packParents_of_mem_blockB_of_ne (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t} (hji : j ≠ i)
    {x : Fin n} (hx : x ∈ blockB n d j) :
    packParents n d i x = if i.val < j.val then blockB n d i else blockA n d i := by
  rcases (mem_blockB n d j x).mp hx with ⟨h1, h2⟩
  have hj := j.isLt
  have hlt : x.val < 2 * t * d := by
    have hle : (2 * j.val + 2) * d ≤ 2 * t * d := Nat.mul_le_mul_right d (by omega)
    omega
  have h2' : x.val < (2 * j.val + 1 + 1) * d := by
    rwa [show 2 * j.val + 1 + 1 = 2 * j.val + 2 by omega]
  have hq : x.val / d = 2 * j.val + 1 := div_eq_of_mem_interval h1 h2'
  have hjne : j.val ≠ i.val := Fin.val_ne_of_ne hji
  simp only [packParents, if_pos hlt]
  rw [hq, show (2 * j.val + 1) % 2 = 1 by omega, if_neg (by omega),
    show (2 * j.val + 1) / 2 = j.val by omega, if_neg hjne]

theorem packParents_of_mem_blockB_of_lt (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t}
    (hij : i.val < j.val) {x : Fin n} (hx : x ∈ blockB n d j) :
    packParents n d i x = blockB n d i := by
  rw [packParents_of_mem_blockB_of_ne n d (fun h => by subst h; omega) hx, if_pos hij]

theorem packParents_of_mem_blockB_of_gt (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t}
    (hji : j.val < i.val) {x : Fin n} (hx : x ∈ blockB n d j) :
    packParents n d i x = blockA n d i := by
  rw [packParents_of_mem_blockB_of_ne n d (fun h => by subst h; omega) hx, if_neg (by omega)]

theorem packParents_of_mem_blockR (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) {x : Fin n}
    (hx : x ∈ blockR n t d) :
    packParents n d i x = blockA n d i := by
  have hx' := (mem_blockR n t d x).mp hx
  simp only [packParents, if_neg (show ¬ x.val < 2 * t * d by omega)]

theorem packParents_mem_A_or_B (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) {x y : Fin n}
    (h : y ∈ packParents n d i x) : y ∈ blockA n d i ∨ y ∈ blockB n d i := by
  rcases mem_partition n t d x with ⟨j, hj⟩ | ⟨j, hj⟩ | hR
  · by_cases hji : j = i
    · subst hji
      rw [packParents_of_mem_blockA_self n d j hj] at h
      exact Or.inl (Finset.mem_filter.mp h).1
    · rw [packParents_of_mem_blockA_of_ne n d hji hj] at h
      by_cases hij : i.val < j.val
      · rw [if_pos hij] at h; exact Or.inl h
      · rw [if_neg hij] at h; exact Or.inr h
  · by_cases hji : j = i
    · subst hji
      rw [packParents_of_mem_blockB_self n d j hj] at h
      exact Or.inl h
    · rw [packParents_of_mem_blockB_of_ne n d hji hj] at h
      by_cases hij : i.val < j.val
      · rw [if_pos hij] at h; exact Or.inr h
      · rw [if_neg hij] at h; exact Or.inl h
  · rw [packParents_of_mem_blockR n d i hR] at h
    exact Or.inl h

/-- Elimination ordering placing `blockA i` first, then `blockB i`, then all remaining vertices. -/
def packOrder (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) (x : Fin n) : ℕ :=
  if x ∈ blockA n d i then x.val
  else if x ∈ blockB n d i then n + x.val
  else 2 * n + x.val

theorem packOrder_injective (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) :
    Function.Injective (packOrder n d i) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  unfold packOrder at h
  by_cases hxA : x ∈ blockA n d i <;> by_cases hxB : x ∈ blockB n d i <;>
    by_cases hyA : y ∈ blockA n d i <;> by_cases hyB : y ∈ blockB n d i <;>
    simp only [hxA, hxB, hyA, hyB, ite_true, ite_false] at h <;>
    exact Fin.ext (by omega)

theorem packParents_strictly_earlier (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) {x y : Fin n}
    (h : y ∈ packParents n d i x) : packOrder n d i y < packOrder n d i x := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases hxA : x ∈ blockA n d i
  · rw [packParents_of_mem_blockA_self n d i hxA] at h
    rcases Finset.mem_filter.mp h with ⟨hyA, hlt⟩
    simp only [packOrder, if_pos hxA, if_pos hyA]
    exact hlt
  · by_cases hxB : x ∈ blockB n d i
    · rw [packParents_of_mem_blockB_self n d i hxB] at h
      simp only [packOrder, if_neg hxA, if_pos hxB, if_pos h]
      omega
    · rcases packParents_mem_A_or_B n d i h with hyA | hyB
      · simp only [packOrder, if_neg hxA, if_neg hxB, if_pos hyA]
        omega
      · have hyA : y ∉ blockA n d i :=
          Finset.disjoint_right.mp (disjoint_blockA_blockB n d i i) hyB
        simp only [packOrder, if_neg hxA, if_neg hxB, if_neg hyA, if_pos hyB]
        omega

/-- The `i`-th spanning subgraph in the explicit `t`-fold packing of `K_n`. -/
def packGraph (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => y ∈ packParents n d i x

@[simp]
theorem packGraph_adj (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) (x y : Fin n) :
    (packGraph n d i).Adj x y ↔ y ∈ packParents n d i x ∨ x ∈ packParents n d i y := by
  simp only [packGraph, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  rintro (h | h) rfl <;> exact lt_irrefl _ (packParents_strictly_earlier n d i h)

instance instDecidableRelPackGraph (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) :
    DecidableRel (packGraph n d i).Adj := fun x y =>
  decidable_of_iff (y ∈ packParents n d i x ∨ x ∈ packParents n d i y)
    (packGraph_adj n d i x y).symm

theorem packParents_card_of_mem_blockA (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) {x : Fin n}
    (hx : x ∈ blockA n d i) : (packParents n d i x).card = x.val - 2 * i.val * d := by
  rcases (mem_blockA n d i x).mp hx with ⟨h1, h2⟩
  rw [packParents_of_mem_blockA_self n d i hx]
  have hlen : 2 * i.val * d + (x.val - 2 * i.val * d) ≤ n := by
    have := x.isLt
    omega
  have heq :
      (blockA n d i).filter (fun y => y.val < x.val) =
      Finset.univ.filter (fun y : Fin n =>
        2 * i.val * d ≤ y.val ∧ y.val < 2 * i.val * d + (x.val - 2 * i.val * d)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockA]
    constructor
    · rintro ⟨⟨hy1, _⟩, hylt⟩; omega
    · rintro ⟨hy1, hy2⟩; exact ⟨⟨hy1, by omega⟩, by omega⟩
  rw [heq]
  exact card_interval_fin hlen

theorem packParents_card_of_not_mem_blockA {n t d : ℕ} (hn : 2 * t * d ≤ n)
    (i : Fin t) {x : Fin n} (hx : x ∉ blockA n d i) :
    (packParents n d i x).card = d := by
  rcases mem_partition n t d x with ⟨j, hj⟩ | ⟨j, hj⟩ | hR
  · have hji : j ≠ i := fun h => hx (h ▸ hj)
    rw [packParents_of_mem_blockA_of_ne n d hji hj]
    by_cases hij : i.val < j.val
    · rw [if_pos hij]; exact card_blockA hn i
    · rw [if_neg hij]; exact card_blockB hn i
  · by_cases hji : j = i
    · subst hji
      rw [packParents_of_mem_blockB_self n d j hj]
      exact card_blockA hn j
    · rw [packParents_of_mem_blockB_of_ne n d hji hj]
      by_cases hij : i.val < j.val
      · rw [if_pos hij]; exact card_blockB hn i
      · rw [if_neg hij]; exact card_blockA hn i
  · rw [packParents_of_mem_blockR n d i hR]
    exact card_blockA hn i

theorem packParents_card_le {n t d : ℕ} (hn : 2 * t * d ≤ n) (i : Fin t) (x : Fin n) :
    (packParents n d i x).card ≤ d := by
  by_cases hx : x ∈ blockA n d i
  · rw [packParents_card_of_mem_blockA n d i hx]
    rcases (mem_blockA n d i x).mp hx with ⟨_, h2⟩
    have hstep : (2 * i.val + 1) * d = 2 * i.val * d + d := by ring
    omega
  · exact le_of_eq (packParents_card_of_not_mem_blockA hn i hx)

theorem packGraph_adj_of_mem_blockA (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) {x y : Fin n}
    (hx : x ∈ blockA n d i) (hy : y ∈ blockA n d i) (hxy : x ≠ y) :
    (packGraph n d i).Adj x y := by
  rw [packGraph_adj]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
  · right
    rw [packParents_of_mem_blockA_self n d i hy]
    exact Finset.mem_filter.mpr ⟨hx, hlt⟩
  · left
    rw [packParents_of_mem_blockA_self n d i hx]
    exact Finset.mem_filter.mpr ⟨hy, hgt⟩

theorem packGraph_backward_eq (n : ℕ) {t : ℕ} (d : ℕ) (i : Fin t) (x : Fin n)
    [DecidableRel (packGraph n d i).Adj] :
    Finset.univ.filter (fun y => (packGraph n d i).Adj x y ∧
      packOrder n d i y < packOrder n d i x) = packParents n d i x := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, packGraph_adj]
  constructor
  · rintro ⟨h | h, hlt⟩
    · exact h
    · have := packParents_strictly_earlier n d i h
      omega
  · intro h
    exact ⟨Or.inl h, packParents_strictly_earlier n d i h⟩

theorem packGraph_backward_card_le {n t d : ℕ} (hn : 2 * t * d ≤ n) (i : Fin t) (x : Fin n)
    [DecidableRel (packGraph n d i).Adj] :
    (Finset.univ.filter fun y => (packGraph n d i).Adj x y ∧
      packOrder n d i y < packOrder n d i x).card ≤ d := by
  rw [packGraph_backward_eq]
  exact packParents_card_le hn i x

/-! ### 4. Pairwise edge-disjointness -/

private theorem not_adj_of_packParents_of_lt {n t : ℕ} (d : ℕ) {i j : Fin t}
    (hij : i.val < j.val) {x y : Fin n}
    (hxi : y ∈ packParents n d i x) (hxj : (packGraph n d j).Adj x y) : False := by
  have hy_i : y ∈ blockA n d i ∨ y ∈ blockB n d i := packParents_mem_A_or_B n d i hxi
  have hne : i ≠ j := fun h => by subst h; omega
  rw [packGraph_adj] at hxj
  rcases hxj with hyj | hxyj
  · have hy_j := packParents_mem_A_or_B n d j hyj
    rcases hy_i with hyA | hyB <;> rcases hy_j with hyA' | hyB'
    · exact Finset.disjoint_left.mp (disjoint_blockA_blockA n d hne) hyA hyA'
    · exact Finset.disjoint_left.mp (disjoint_blockA_blockB n d i j) hyA hyB'
    · exact Finset.disjoint_left.mp (disjoint_blockA_blockB n d j i) hyA' hyB
    · exact Finset.disjoint_left.mp (disjoint_blockB_blockB n d hne) hyB hyB'
  · rcases hy_i with hyA | hyB
    · rw [packParents_of_mem_blockA_of_gt n d hij hyA] at hxyj
      rw [packParents_of_mem_blockB_of_lt n d hij hxyj] at hxi
      exact Finset.disjoint_left.mp (disjoint_blockA_blockB n d i i) hyA hxi
    · rw [packParents_of_mem_blockB_of_gt n d hij hyB] at hxyj
      rw [packParents_of_mem_blockA_of_lt n d hij hxyj] at hxi
      exact Finset.disjoint_left.mp (disjoint_blockA_blockB n d i i) hxi hyB

theorem packGraph_pairwise_disjoint (n : ℕ) {t : ℕ} (d : ℕ) {i j : Fin t} (hij : i ≠ j)
    (x y : Fin n) (h : (packGraph n d i).Adj x y) : ¬ (packGraph n d j).Adj x y := by
  intro hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · rw [packGraph_adj] at h
    rcases h with h | h
    · exact not_adj_of_packParents_of_lt d hlt h hj
    · exact not_adj_of_packParents_of_lt d hlt h (((packGraph n d j).adj_comm x y).mp hj)
  · rw [packGraph_adj] at hj
    rcases hj with hj | hj
    · exact not_adj_of_packParents_of_lt d hgt hj h
    · exact not_adj_of_packParents_of_lt d hgt hj (((packGraph n d i).adj_comm x y).mp h)

/-! ### 5–6. Backward-neighbor edge counting, `card_packGraph_edges`, and sparsity -/

/-- Number of edges of `G` with both endpoints in `X`. -/
noncomputable def internalEdgeCard {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X).card

theorem internalEdgeCard_eq_card_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (X : Finset V)
    [DecidablePred fun e : Sym2 V => ∀ v ∈ e, v ∈ X] :
    internalEdgeCard G X = (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X).card := by
  unfold internalEdgeCard
  refine congrArg Finset.card ?_
  ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]

theorem internalEdgeCard_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    internalEdgeCard G Finset.univ = Fintype.card G.edgeSet := by
  classical
  rw [internalEdgeCard_eq_card_filter G Finset.univ, ← Set.toFinset_card]
  refine congrArg Finset.card ?_
  ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_univ,
    implies_true, and_true, Set.mem_toFinset]

theorem internalEdgeCard_eq_sum_backward {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (ord : V → ℕ) (hord : Function.Injective ord) (X : Finset V) :
    internalEdgeCard H X =
      ∑ x ∈ X, (X.filter fun y => H.Adj x y ∧ ord y < ord x).card := by
  classical
  rw [internalEdgeCard_eq_card_filter H X, ← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff]
    refine ⟨hp.2.2.1, ?_⟩
    rintro v (rfl | rfl)
    · exact hp.1
    · exact hp.2.1
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter] at h₁ h₂
    rcases h₁ with ⟨_, _, _, hlt₁⟩
    rcases h₂ with ⟨_, _, _, hlt₂⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
  · intro e he
    revert he
    refine Sym2.ind (fun a b he => ?_) e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff] at he
    have ha : a ∈ X := he.2 a (Or.inl rfl)
    have hb : b ∈ X := he.2 b (Or.inr rfl)
    have hne : ord a ≠ ord b := fun h => H.ne_of_adj he.1 (hord h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨⟨b, a⟩, ?_, Sym2.eq_swap⟩
      simp only [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨hb, ha, (H.adj_comm a b).mp he.1, hlt⟩
    · refine ⟨⟨a, b⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨ha, hb, he.1, hlt⟩

theorem card_internalEdges_eq_sum_backward {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] [DecidableRel H.Adj]
    (ord : V → ℕ) (hord : Function.Injective ord) (X : Finset V)
    [DecidablePred fun e : Sym2 V => ∀ v ∈ e, v ∈ X] :
    (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X).card =
      ∑ x ∈ X, (X.filter fun y => H.Adj x y ∧ ord y < ord x).card := by
  rw [← internalEdgeCard_eq_card_filter H X, internalEdgeCard_eq_sum_backward H ord hord X]

theorem card_edges_eq_sum_backward {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] [DecidableRel H.Adj]
    (ord : V → ℕ) (hord : Function.Injective ord) :
    Fintype.card H.edgeSet =
      ∑ x : V, (Finset.univ.filter fun y => H.Adj x y ∧ ord y < ord x).card := by
  rw [← internalEdgeCard_univ H, internalEdgeCard_eq_sum_backward H ord hord Finset.univ]

private theorem sum_range_add_rigidityDeficit (d : ℕ) :
    (∑ k ∈ Finset.range d, k) + rigidityDeficit d = d * d := by
  induction d with
  | zero => simp [rigidityDeficit]
  | succ m ih =>
    have hrec : rigidityDeficit (m + 1) = m + 1 + rigidityDeficit m := by
      have h1 := twice_rigidityDeficit (m + 1)
      have h0 := twice_rigidityDeficit m
      have hpoly : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    rw [Finset.sum_range_succ, hrec]
    omega

private theorem sum_range_min_add_rigidityDeficit {d k : ℕ} (h : d ≤ k) :
    (∑ r ∈ Finset.range k, min d r) + rigidityDeficit d = d * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    have heq : ∑ r ∈ Finset.range d, min d r = ∑ r ∈ Finset.range d, r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      exact min_eq_right (le_of_lt (Finset.mem_range.mp hr))
    rw [heq]
    exact sum_range_add_rigidityDeficit d
  | succ j ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, min_eq_left (Nat.le_add_right d j)]
    have hmul : d * (d + j + 1) = d * (d + j) + d := by ring
    omega

theorem card_packGraph_edges (n : ℕ) {t : ℕ} (d : ℕ) (hn : 2 * t * d ≤ n) (i : Fin t)
    [Fintype (packGraph n d i).edgeSet] :
    Fintype.card (packGraph n d i).edgeSet + rigidityDeficit d = d * n := by
  rw [card_edges_eq_sum_backward (packGraph n d i) (packOrder n d i) (packOrder_injective n d i)]
  have hsum_eq :
      (∑ x : Fin n, (Finset.univ.filter fun y =>
        (packGraph n d i).Adj x y ∧ packOrder n d i y < packOrder n d i x).card) =
      ∑ x : Fin n, (packParents n d i x).card := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [packGraph_backward_eq]
  rw [hsum_eq, ← Finset.sum_add_sum_compl (blockA n d i)]
  have hbd : 2 * i.val * d + d ≤ n := blockA_upper_le hn i
  have hstep : (2 * i.val + 1) * d = 2 * i.val * d + d := by ring
  have hA : ∑ x ∈ blockA n d i, (packParents n d i x).card = ∑ k ∈ Finset.range d, k := by
    symm
    refine Finset.sum_bij
      (fun k hk => (⟨2 * i.val * d + k, by have := Finset.mem_range.mp hk; omega⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [mem_blockA, hstep]
      omega
    · intro k₁ _ k₂ _ heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · intro x hx
      rcases (mem_blockA n d i x).mp hx with ⟨hx1, hx2⟩
      exact ⟨x.val - 2 * i.val * d, Finset.mem_range.mpr (by omega),
        Fin.ext (by dsimp only; omega)⟩
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      have hmem : (⟨2 * i.val * d + k, by omega⟩ : Fin n) ∈ blockA n d i := by
        simp only [mem_blockA, hstep]
        omega
      rw [packParents_card_of_mem_blockA n d i hmem]
      dsimp only
      omega
  have hAc : ∑ x ∈ (blockA n d i)ᶜ, (packParents n d i x).card = (n - d) * d := by
    calc
      ∑ x ∈ (blockA n d i)ᶜ, (packParents n d i x).card
          = ∑ _x ∈ (blockA n d i)ᶜ, d :=
            Finset.sum_congr rfl fun x hx =>
              packParents_card_of_not_mem_blockA hn i (Finset.mem_compl.mp hx)
      _ = (blockA n d i)ᶜ.card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ = (n - d) * d := by rw [Finset.card_compl, Fintype.card_fin, card_blockA hn i]
  have hd_le_n : d ≤ n := by omega
  have hsr := sum_range_add_rigidityDeficit d
  have hsub : (n - d) * d + d * d = d * n := by
    rw [← add_mul, Nat.sub_add_cancel hd_le_n, mul_comm]
  rw [hA, hAc]
  linarith

private theorem exists_max_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hs : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun y hy => by rw [Finset.mem_singleton.mp hy]⟩
    · obtain ⟨m, hm, hmax⟩ := ih ht
      by_cases h : f a ≤ f m
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact h
        · exact hmax y hy'
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact le_rfl
        · exact le_trans (hmax y hy') (by omega)

private theorem sum_backward_le_sum_range_min {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (ord : V → ℕ) (hord : Function.Injective ord) (d : ℕ)
    (hdeg : ∀ x : V, (Finset.univ.filter fun y => H.Adj x y ∧ ord y < ord x).card ≤ d) :
    ∀ (k : ℕ) (X : Finset V), X.card = k →
      (∑ x ∈ X, (X.filter fun y => H.Adj x y ∧ ord y < ord x).card) ≤
        ∑ r ∈ Finset.range k, min d r := by
  intro k
  induction k with
  | zero =>
    intro X hX
    rw [Finset.card_eq_zero.mp hX]
    simp
  | succ m ih =>
    intro X hX
    have hne : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨xmax, hxmax, hmax⟩ := exists_max_nat X ord hne
    have hX' : (X.erase xmax).card = m := by
      rw [Finset.card_erase_of_mem hxmax, hX]
      omega
    rw [← Finset.add_sum_erase X
      (fun x => (X.filter fun y => H.Adj x y ∧ ord y < ord x).card) hxmax]
    have hrest :
        (∑ x ∈ X.erase xmax, (X.filter fun y => H.Adj x y ∧ ord y < ord x).card) =
          ∑ x ∈ X.erase xmax,
            ((X.erase xmax).filter fun y => H.Adj x y ∧ ord y < ord x).card := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxX⟩
      have hxlt : ord x < ord xmax :=
        lt_of_le_of_ne (hmax x hxX) fun heq => hxne (hord heq)
      refine congrArg Finset.card ?_
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hyX, hadj, hylt⟩
        refine ⟨⟨?_, hyX⟩, hadj, hylt⟩
        rintro rfl
        omega
      · rintro ⟨⟨_, hyX⟩, hadj, hylt⟩
        exact ⟨hyX, hadj, hylt⟩
    have htop_d : (X.filter fun y => H.Adj xmax y ∧ ord y < ord xmax).card ≤ d := by
      refine le_trans (Finset.card_le_card ?_) (hdeg xmax)
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.2
    have htop_m : (X.filter fun y => H.Adj xmax y ∧ ord y < ord xmax).card ≤ m := by
      rw [← hX']
      refine Finset.card_le_card ?_
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyX, _, hylt⟩
      refine Finset.mem_erase.mpr ⟨?_, hyX⟩
      rintro rfl
      omega
    have htop : (X.filter fun y => H.Adj xmax y ∧ ord y < ord xmax).card ≤ min d m :=
      le_min htop_d htop_m
    have hih := ih (X.erase xmax) hX'
    rw [hrest, Finset.sum_range_succ]
    omega

theorem backwardBounded_sparsity_internal {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (ord : V → ℕ) (hord : Function.Injective ord) (d : ℕ)
    (hdeg : ∀ x : V, (Finset.univ.filter fun y => H.Adj x y ∧ ord y < ord x).card ≤ d)
    (X : Finset V) (hX : d ≤ X.card) :
    internalEdgeCard H X + rigidityDeficit d ≤ d * X.card := by
  rw [internalEdgeCard_eq_sum_backward H ord hord X]
  have h1 := sum_backward_le_sum_range_min H ord hord d hdeg X.card X rfl
  have h2 := sum_range_min_add_rigidityDeficit hX
  omega

theorem backwardBounded_sparsity {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] [DecidableRel H.Adj]
    (ord : V → ℕ) (hord : Function.Injective ord) (d : ℕ)
    (hdeg : ∀ x : V, (Finset.univ.filter fun y => H.Adj x y ∧ ord y < ord x).card ≤ d)
    (X : Finset V) [DecidablePred fun e : Sym2 V => ∀ v ∈ e, v ∈ X] (hX : d ≤ X.card) :
    (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X).card + rigidityDeficit d ≤ d * X.card := by
  rw [← internalEdgeCard_eq_card_filter H X]
  exact backwardBounded_sparsity_internal H ord hord d hdeg X hX

theorem packGraph_sparsity_internal {n t d : ℕ} (hn : 2 * t * d ≤ n) (i : Fin t)
    (X : Finset (Fin n)) (hX : d ≤ X.card) :
    internalEdgeCard (packGraph n d i) X + rigidityDeficit d ≤ d * X.card :=
  backwardBounded_sparsity_internal (packGraph n d i) (packOrder n d i)
    (packOrder_injective n d i) d (fun x => packGraph_backward_card_le hn i x) X hX

/-! ### 7–8. Transport to arbitrary finite vertex sets and specialization to `t = 2` -/

theorem exists_complete_pack_t {V : Type*} [Fintype V] [DecidableEq V]
    (t d : ℕ) (hn : 2 * t * d ≤ Fintype.card V) :
    ∃ (H : Fin t → SimpleGraph V) (ord : Fin t → V → ℕ),
      (∀ i, Function.Injective (ord i)) ∧
      (∀ i j, i ≠ j → ∀ u v, (H i).Adj u v → ¬ (H j).Adj u v) ∧
      (∀ i (x : V) [DecidableRel (H i).Adj],
        (Finset.univ.filter fun y => (H i).Adj x y ∧ ord i y < ord i x).card ≤ d) ∧
      (∀ i [Fintype (H i).edgeSet],
        Fintype.card (H i).edgeSet + rigidityDeficit d = d * Fintype.card V) ∧
      (∀ i [Fintype (H i).edgeSet] (X : Finset V)
        [DecidablePred fun e : Sym2 V => ∀ v ∈ e, v ∈ X], d ≤ X.card →
        ((H i).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X).card + rigidityDeficit d ≤
          d * X.card) := by
  classical
  let n := Fintype.card V
  have hn' : 2 * t * d ≤ n := hn
  let e : V ≃ Fin n := Fintype.equivFin V
  let H : Fin t → SimpleGraph V := fun i => (packGraph n d i).comap e
  let ord : Fin t → V → ℕ := fun i x => packOrder n d i (e x)
  have hord : ∀ i, Function.Injective (ord i) := fun i =>
    (packOrder_injective n d i).comp e.injective
  have hdisj : ∀ i j, i ≠ j → ∀ u v, (H i).Adj u v → ¬ (H j).Adj u v := by
    intro i j hij u v huv
    exact packGraph_pairwise_disjoint n d hij (e u) (e v) huv
  have hback_eq : ∀ (i : Fin t) (x : V) [DecidableRel (H i).Adj],
      (Finset.univ.filter fun y => (H i).Adj x y ∧ ord i y < ord i x).card =
        (Finset.univ.filter fun y => (packGraph n d i).Adj (e x) y ∧
          packOrder n d i y < packOrder n d i (e x)).card := by
    intro i x _
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, ord,
        SimpleGraph.comap_adj] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ heq
      exact e.injective heq
    · intro z hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, ord,
        SimpleGraph.comap_adj, Equiv.apply_symm_apply] at hz ⊢
      exact hz
  have hdeg : ∀ i (x : V) [DecidableRel (H i).Adj],
      (Finset.univ.filter fun y => (H i).Adj x y ∧ ord i y < ord i x).card ≤ d := by
    intro i x _
    rw [hback_eq i x]
    exact packGraph_backward_card_le hn' i (e x)
  have hcard : ∀ i [Fintype (H i).edgeSet],
      Fintype.card (H i).edgeSet + rigidityDeficit d = d * n := by
    intro i _
    rw [card_edges_eq_sum_backward (H i) (ord i) (hord i)]
    have hsum :
        (∑ x : V, (Finset.univ.filter fun y => (H i).Adj x y ∧ ord i y < ord i x).card) =
          Fintype.card (packGraph n d i).edgeSet := by
      rw [card_edges_eq_sum_backward (packGraph n d i) (packOrder n d i)
        (packOrder_injective n d i)]
      exact Fintype.sum_equiv e _ _ fun x => hback_eq i x
    rw [hsum]
    exact card_packGraph_edges n d hn' i
  have hsparse : ∀ i [Fintype (H i).edgeSet] (X : Finset V)
      [DecidablePred fun s : Sym2 V => ∀ v ∈ s, v ∈ X], d ≤ X.card →
      ((H i).edgeFinset.filter fun s => ∀ v ∈ s, v ∈ X).card + rigidityDeficit d ≤
        d * X.card := by
    intro i _ X _ hX
    exact backwardBounded_sparsity (H i) (ord i) (hord i) d (fun x => hdeg i x) X hX
  exact ⟨H, ord, hord, hdisj, hdeg, hcard, hsparse⟩

theorem exists_two_disjoint_d_tight_of_complete {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (_hd : 1 ≤ d) (hn : 4 * d ≤ Fintype.card V) :
    ∃ (G₁ G₂ : SimpleGraph V) (ord₁ ord₂ : V → ℕ),
      Function.Injective ord₁ ∧ Function.Injective ord₂ ∧
      (∀ u v, G₁.Adj u v → ¬ G₂.Adj u v) ∧
      (∀ (x : V) [DecidableRel G₁.Adj],
        (Finset.univ.filter fun y => G₁.Adj x y ∧ ord₁ y < ord₁ x).card ≤ d) ∧
      (∀ (x : V) [DecidableRel G₂.Adj],
        (Finset.univ.filter fun y => G₂.Adj x y ∧ ord₂ y < ord₂ x).card ≤ d) ∧
      (∀ [Fintype G₁.edgeSet],
        Fintype.card G₁.edgeSet + rigidityDeficit d = d * Fintype.card V) ∧
      (∀ [Fintype G₂.edgeSet],
        Fintype.card G₂.edgeSet + rigidityDeficit d = d * Fintype.card V) ∧
      (∀ [Fintype G₁.edgeSet] (X : Finset V)
        [DecidablePred fun e : Sym2 V => ∀ v ∈ e, v ∈ X], d ≤ X.card →
        (G₁.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X).card + rigidityDeficit d ≤ d * X.card) ∧
      (∀ [Fintype G₂.edgeSet] (X : Finset V)
        [DecidablePred fun e : Sym2 V => ∀ v ∈ e, v ∈ X], d ≤ X.card →
        (G₂.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X).card + rigidityDeficit d ≤
          d * X.card) := by
  obtain ⟨H, ord, hord, hdisj, hdeg, hcard, hsparse⟩ :=
    exists_complete_pack_t (V := V) 2 d (by omega)
  exact ⟨H 0, H 1, ord 0, ord 1, hord 0, hord 1, hdisj 0 1 (by decide),
    hdeg 0, hdeg 1, hcard 0, hcard 1, hsparse 0, hsparse 1⟩

/-! ### 9. Bridge to `edgeCount`, `HasSparseRankSize`, and `SparsePacking` -/

theorem internalEdgeCard_eq_card_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) [Fintype (G.induce (X : Set V)).edgeSet] :
    internalEdgeCard G X = Fintype.card (G.induce (X : Set V)).edgeSet := by
  classical
  rw [internalEdgeCard_eq_card_filter G X, ← Set.toFinset_card]
  symm
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    revert he
    refine Sym2.ind (fun a b he => ?_) e
    simp only [Set.mem_toFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    change s(a.val, b.val) ∈ _
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff]
    refine ⟨he, ?_⟩
    rintro v (rfl | rfl)
    · exact Finset.mem_coe.mp a.property
    · exact Finset.mem_coe.mp b.property
  · intro e₁ _ e₂ _ heq
    revert heq
    refine Sym2.ind (fun a₁ b₁ => Sym2.ind (fun a₂ b₂ heq => ?_) e₂) e₁
    change s(a₁.val, b₁.val) = s(a₂.val, b₂.val) at heq
    rw [Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  · intro e he
    revert he
    refine Sym2.ind (fun a b he => ?_) e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff] at he
    have ha : a ∈ (X : Set V) := Finset.mem_coe.mpr (he.2 a (Or.inl rfl))
    have hb : b ∈ (X : Set V) := Finset.mem_coe.mpr (he.2 b (Or.inr rfl))
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
    simp only [Set.mem_toFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
    exact he.1

theorem hasSparseRankSize_of_backwardBounded_of_edgeCount_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] [DecidableRel H.Adj]
    (ord : V → ℕ) (hord : Function.Injective ord) (d : ℕ)
    (hdeg : ∀ x : V, (Finset.univ.filter fun y => H.Adj x y ∧ ord y < ord x).card ≤ d)
    (hcard : Fintype.card H.edgeSet + rigidityDeficit d = d * Fintype.card V)
    (hle : ∀ X : Finset V, edgeCount H X ≤ internalEdgeCard H X) :
    HasSparseRankSize H d :=
  ⟨hcard, fun X hX =>
    le_trans (Nat.add_le_add_right (hle X) _)
      (backwardBounded_sparsity_internal H ord hord d hdeg X hX)⟩

theorem edgeCount_eq_internalEdgeCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (X : Finset V) :
    edgeCount G X = internalEdgeCard G X := by
  classical
  rw [edgeCount, internalEdges, internalEdgeCard_eq_card_filter G X]
  refine Finset.card_bij (fun e _ => (e : Sym2 V)) ?_ ?_ ?_
  · rintro ⟨s, hs⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hs, he⟩
  · intro e₁ _ e₂ _ heq
    exact Subtype.ext heq
  · intro s hs
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hs
    exact ⟨⟨s, hs.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hs.2, rfl⟩

theorem hasSparseRankSize_of_backwardBounded {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] [DecidableRel H.Adj]
    (ord : V → ℕ) (hord : Function.Injective ord) (d : ℕ)
    (hdeg : ∀ x : V, (Finset.univ.filter fun y => H.Adj x y ∧ ord y < ord x).card ≤ d)
    (hcard : Fintype.card H.edgeSet + rigidityDeficit d = d * Fintype.card V) :
    HasSparseRankSize H d :=
  hasSparseRankSize_of_backwardBounded_of_edgeCount_le H ord hord d hdeg hcard
    fun X => le_of_eq (edgeCount_eq_internalEdgeCard H X)

theorem hasSparseRankSize_packGraph (n : ℕ) {t : ℕ} (d : ℕ) (hn : 2 * t * d ≤ n) (i : Fin t)
    [Fintype (packGraph n d i).edgeSet] :
    HasSparseRankSize (packGraph n d i) d := by
  refine hasSparseRankSize_of_backwardBounded (packGraph n d i) (packOrder n d i)
    (packOrder_injective n d i) d (fun x => packGraph_backward_card_le hn i x) ?_
  rw [Fintype.card_fin]
  exact card_packGraph_edges n d hn i

theorem exists_complete_pack_t_sparse {V : Type*} [Fintype V] [DecidableEq V]
    (t d : ℕ) (hn : 2 * t * d ≤ Fintype.card V) :
    ∃ H : Fin t → SimpleGraph V,
      (∀ i j, i ≠ j → ∀ u v, (H i).Adj u v → ¬ (H j).Adj u v) ∧
      (∀ i [Fintype (H i).edgeSet], HasSparseRankSize (H i) d) := by
  classical
  obtain ⟨H, ord, hord, hdisj, hdeg, hcard, _⟩ := exists_complete_pack_t (V := V) t d hn
  refine ⟨H, hdisj, fun i _ => ?_⟩
  exact hasSparseRankSize_of_backwardBounded (H i) (ord i) (hord i) d
    (fun x => hdeg i x) (hcard i)

theorem sparsePacking_top_of_four_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (hn : 4 * d ≤ Fintype.card V) :
    SparsePacking (⊤ : SimpleGraph V) d := by
  classical
  unfold SparsePacking
  obtain ⟨H, hdisj, hsparse⟩ := exists_complete_pack_t_sparse (V := V) 2 d (by omega)
  exact ⟨H 0, H 1, le_top, le_top, hdisj 0 1 (by decide), hsparse 0, hsparse 1⟩

end Thomassen
