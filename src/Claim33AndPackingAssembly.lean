import BernoulliQ
import HistoryMeasureBridge
import GraphNeighborBridge
import QConditionalAverage
import ParameterBounds
import OutsideUContribution
import MatroidElimination
import PackingInduction
import Targets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

namespace Thomassen

open scoped BigOperators

universe u

/-! ### Part A: Full Claim 3.3 Assembly -/

private lemma mem_randomSubset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (ω : V → Bool) (u : V) : u ∈ randomSubset ω ↔ ω u = true := by
  simp [randomSubset]

private lemma ncard_coe_eq_card {α : Type*} (s : Finset α) : (s : Set α).ncard = s.card := by
  simp

private lemma ncard_setOf_eq_filter_card {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    ({a : α | p a}).ncard = (Finset.univ.filter p).card := by
  have h : {a : α | p a} = ((Finset.univ.filter p : Finset α) : Set α) := by
    ext a
    simp
  rw [h, ncard_coe_eq_card]

theorem fairBits_outside_Q_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (S : Finset V) (hvS : v ∉ S) (t k : ℕ) (htk : 0 < t * k) (hS : t * k ≤ S.card)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (fairBitsMeasure (V := V)).real
      {ω | ω v = false ∧ ((1 - η) * (t * k : ℝ) / 2) < (S ∩ randomSubset ω).card} ≥
      (1 / 2 : ℝ) * (1 - Real.exp (-η ^ 2 * (t * k : ℝ) / 4)) := by
  classical
  haveI : Nonempty V := ⟨v⟩
  let flip : (V → Bool) → (V → Bool) := fun ω u => if u = v then !ω v else ω u
  have hflip_inv : ∀ ω, flip (flip ω) = ω := by
    intro ω
    funext u
    by_cases h : u = v <;> simp [flip, h]
  have hflip_sub : ∀ ω, S ∩ randomSubset (flip ω) = S ∩ randomSubset ω := by
    intro ω
    ext u
    simp only [Finset.mem_inter, mem_randomSubset_iff]
    constructor <;> rintro ⟨hu, h⟩ <;> refine ⟨hu, ?_⟩
    · have huv : u ≠ v := fun heq => hvS (heq ▸ hu)
      simpa [flip, huv] using h
    · have huv : u ≠ v := fun heq => hvS (heq ▸ hu)
      simpa [flip, huv] using h
  have hEq :
      (fairBitsMeasure (V := V)).real
        {ω | ω v = false ∧ ((1 - η) * (t * k : ℝ) / 2) < (S ∩ randomSubset ω).card} =
      (fairBitsMeasure (V := V)).real
        {ω | ω v = true ∧ ((1 - η) * (t * k : ℝ) / 2) < (S ∩ randomSubset ω).card} := by
    rw [fairBitsMeasure_real_eq_card_ratio, fairBitsMeasure_real_eq_card_ratio]
    apply congrArg (fun n : ℕ => (n : ℝ) / (Fintype.card (V → Bool) : ℝ))
    rw [ncard_setOf_eq_filter_card, ncard_setOf_eq_filter_card]
    refine Finset.card_bij (fun ω _ => flip ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact ⟨by simp [flip, hω.1], by rw [hflip_sub ω]; exact hω.2⟩
    · intro ω₁ _ ω₂ _ h
      have h' := congrArg flip h
      simpa [hflip_inv] using h'
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine ⟨flip ω, ?_, hflip_inv ω⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [flip, hω.1], by rw [hflip_sub ω]; exact hω.2⟩
  rw [hEq]
  exact fairBits_paper_Q_probability_lower_bound v S hvS t k htk hS η hη0 hη1

theorem claim33_parameter_identities (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t) :
    (1 - (9 / 20 : ℝ)) * ((t * (5 * d * (d + 1)) : ℕ) : ℝ) / 2 =
        (t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1)) ∧
    (9 / 20 : ℝ) ^ 2 * ((t * (5 * d * (d + 1)) : ℕ) : ℝ) / 4 =
        (81 / 320 : ℝ) * t * d * (d + 1) ∧
    ((t * d : ℕ) : ℝ) ≤ (t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1)) ∧
    0 ≤ (d : ℝ) - (d : ℝ) * (d + 1) /
        (2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast
    ring
  · push_cast
    ring
  · push_cast
    have hdiff : (t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1)) - (t : ℝ) * d =
        ((t : ℝ) * d) * ((11 / 8 : ℝ) * d + 3 / 8) := by ring
    have hnn : 0 ≤ ((t : ℝ) * d) * ((11 / 8 : ℝ) * d + 3 / 8) := by positivity
    linarith
  · have h1 : (d : ℝ) + 1 ≤ (11 / 8 : ℝ) * d * (d + 1) - d := by nlinarith
    have h2 : (0 : ℝ) < (11 / 8 : ℝ) * d * (d + 1) - d := by linarith
    have hden : (0 : ℝ) < 2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d)) := by positivity
    have h3 : (d : ℝ) + 1 ≤ 2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d)) := by nlinarith
    rw [sub_nonneg, div_le_iff₀ hden]
    nlinarith

theorem claim33_vertex_score_ge_two_td (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (e_in e_out : ℝ)
    (h_in : e_in ≥ (t : ℝ) * (1 / 2 : ℝ) *
      (1 - Real.exp (-((81 / 320 : ℝ) * t * d * (d + 1)))) *
      ((d : ℝ) - (d : ℝ) * (d + 1) /
        (2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d)))))
    (h_out : e_out ≥ (1 / 2 : ℝ) *
      (1 - Real.exp (-((81 / 320 : ℝ) * t * d * (d + 1)))) * ((t * d : ℕ) : ℝ)) :
    2 * (e_in + e_out) + (1 / 2 : ℝ) ≥ ((2 * t * d : ℕ) : ℝ) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have hrd : (0 : ℝ) < (11 / 8 : ℝ) * d * (d + 1) - d := by nlinarith
  have hrd0 : (11 / 8 : ℝ) * d * (d + 1) - d ≠ 0 := hrd.ne'
  set E : ℝ := Real.exp (-((81 / 320 : ℝ) * t * d * (d + 1)))
  set B : ℝ := ((d : ℝ) * (d + 1)) / (4 * ((11 / 8 : ℝ) * d * (d + 1) - d))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hB : 0 ≤ B := by positivity
  have hEB : 0 ≤ E * B := mul_nonneg hE hB
  have herr : E * ((t * d : ℕ) : ℝ) + B ≤ 1 / 4 := claim33_total_error_bound d t hd ht
  have hcancel :
      (t : ℝ) * ((d : ℝ) * (d + 1) / (2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d)))) =
        2 * B := by
    dsimp only [B]
    field_simp
    ring
  have h_in' : (1 - E) * ((t : ℝ) * d - 2 * B) ≤ 2 * e_in := by
    calc (1 - E) * ((t : ℝ) * d - 2 * B)
        = (1 - E) * ((t : ℝ) * ((d : ℝ) -
            (d : ℝ) * (d + 1) / (2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d))))) := by
          rw [mul_sub, mul_sub]
          congr 1
          rw [← hcancel]; ring
      _ = 2 * ((t : ℝ) * (1 / 2 : ℝ) * (1 - E) * ((d : ℝ) -
            (d : ℝ) * (d + 1) / (2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d))))) := by ring
      _ ≤ 2 * e_in := by linarith
  push_cast at h_out herr ⊢
  have hident :
      2 * (t : ℝ) * d - (1 - E) * ((t : ℝ) * d - 2 * B) -
        2 * ((1 / 2 : ℝ) * (1 - E) * ((t : ℝ) * d)) =
      2 * (E * ((t : ℝ) * d) + B) - 2 * (E * B) := by ring
  linarith

theorem averageMinInducedRank_real_ge_of_real_bound {α : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] [Fintype (Equiv.Perm α)]
    (S : Finset α) (v : α) (hv : v ∉ S) (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (hS : ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d)) ≤ (S.card : ℝ)) :
    (averageMinInducedRank (insert v S) ⟨v, Finset.mem_insert_self _ _⟩ d : ℝ) ≥
      (d : ℝ) - (d : ℝ) * (d + 1) /
        (2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hrd : (0 : ℝ) < (11 / 8 : ℝ) * d * (d + 1) - d := by nlinarith
  have hden : (0 : ℝ) < 2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d)) := by positivity
  have hcard_ins : (S.card : ℝ) ≤ ((insert v S).card : ℝ) := by
    have : (insert v S).card = S.card + 1 := by simp [hv]
    rw [this]
    push_cast
    linarith
  have h1 : (d : ℝ) ≤ (11 / 8 : ℝ) * d * (d + 1) - d := by nlinarith
  have h2 : (d : ℝ) ≤ (t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d) := by
    calc (d : ℝ) = 1 * (d : ℝ) := (one_mul _).symm
      _ ≤ (t : ℝ) * (d : ℝ) := by nlinarith
      _ ≤ (t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d) := by nlinarith
  have hd_le : d ≤ (insert v S).card := by
    exact_mod_cast (show (d : ℝ) ≤ ((insert v S).card : ℝ) by linarith)
  have heq := averageMinInducedRank_eq (insert v S) ⟨v, Finset.mem_insert_self _ _⟩
    ⟨v, Finset.mem_insert_self _ _⟩ d hd_le
  rw [heq]
  push_cast
  have hfrac : (d : ℝ) * (d + 1) / (2 * ((insert v S).card : ℝ)) ≤
      (d : ℝ) * (d + 1) / (2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d))) :=
    div_le_div_of_nonneg_left (by positivity) hden (by linarith)
  linarith

def finTupleSplitEquiv {α : Type*} {t : ℕ} (j : Fin t) :
    (Fin t → α) ≃ ((Fin j.1 → α) × α) × (Fin (t - 1 - j.1) → α) where
  toFun π :=
    ((fun i : Fin j.1 => π ⟨i.1, Nat.lt_trans i.2 j.2⟩, π j),
     fun k : Fin (t - 1 - j.1) => π ⟨j.1 + 1 + k.1, by have := j.2; have := k.2; omega⟩)
  invFun x i :=
    if hlt : i.1 < j.1 then x.1.1 ⟨i.1, hlt⟩
    else if _heq : i.1 = j.1 then x.1.2
    else x.2 ⟨i.1 - (j.1 + 1), by have := i.2; have := j.2; omega⟩
  left_inv π := by
    funext i
    dsimp only
    by_cases hlt : i.1 < j.1
    · rw [dif_pos hlt]
    · by_cases heq : i.1 = j.1
      · rw [dif_neg hlt, dif_pos heq]
        exact congrArg π (Fin.ext heq.symm)
      · rw [dif_neg hlt, dif_neg heq]
        exact congrArg π (Fin.ext (by dsimp only; omega))
  right_inv x := by
    rcases x with ⟨⟨p, c⟩, s⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i
      dsimp only
      rw [dif_pos i.2]
    · dsimp only
      rw [dif_neg (Nat.lt_irrefl j.1), dif_pos rfl]
    · funext k
      dsimp only
      have h1 : ¬(j.1 + 1 + k.1 < j.1) := by omega
      have h2 : ¬(j.1 + 1 + k.1 = j.1) := by omega
      rw [dif_neg h1, dif_neg h2]
      exact congrArg s (Fin.ext (by dsimp only; omega))

theorem avg_finTuple_of_prefix_cur {α : Type*} [Fintype α] [Nonempty α]
    {t : ℕ} (j : Fin t) (g : (Fin t → α) → ℝ) (h : (Fin j.1 → α) → α → ℝ)
    (hgh : ∀ π : Fin t → α,
      g π = h (fun i : Fin j.1 => π ⟨i.1, Nat.lt_trans i.2 j.2⟩) (π j)) :
    (∑ π : Fin t → α, g π) / (Fintype.card (Fin t → α) : ℝ) =
      (∑ p : Fin j.1 → α, (∑ x : α, h p x) / (Fintype.card α : ℝ)) /
        (Fintype.card (Fin j.1 → α) : ℝ) := by
  let e := finTupleSplitEquiv (α := α) j
  have hsum : ∑ π : Fin t → α, g π =
      (Fintype.card (Fin (t - 1 - j.1) → α) : ℝ) *
        ∑ p : Fin j.1 → α, ∑ x : α, h p x := by
    calc ∑ π : Fin t → α, g π
        = ∑ z : ((Fin j.1 → α) × α) × (Fin (t - 1 - j.1) → α), g (e.symm z) :=
          (Fintype.sum_equiv e.symm (fun z => g (e.symm z)) g (fun _ => rfl)).symm
      _ = ∑ z : ((Fin j.1 → α) × α) × (Fin (t - 1 - j.1) → α), h z.1.1 z.1.2 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hgh (e.symm z)]
          rcases z with ⟨⟨p, c⟩, s⟩
          have hr : e (e.symm ((p, c), s)) = ((p, c), s) := e.apply_symm_apply _
          have hp : (fun i : Fin j.1 => e.symm ((p, c), s) ⟨i.1, Nat.lt_trans i.2 j.2⟩) = p :=
            congrArg (fun u => u.1.1) hr
          have hc : e.symm ((p, c), s) j = c :=
            congrArg (fun u => u.1.2) hr
          rw [hp, hc]
      _ = ∑ pc : (Fin j.1 → α) × α, ∑ _s : Fin (t - 1 - j.1) → α, h pc.1 pc.2 :=
          Fintype.sum_prod_type _
      _ = ∑ pc : (Fin j.1 → α) × α,
            (Fintype.card (Fin (t - 1 - j.1) → α) : ℝ) * h pc.1 pc.2 := by
          refine Finset.sum_congr rfl fun pc _ => ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card (Fin (t - 1 - j.1) → α) : ℝ) *
            ∑ pc : (Fin j.1 → α) × α, h pc.1 pc.2 := (Finset.mul_sum ..).symm
      _ = (Fintype.card (Fin (t - 1 - j.1) → α) : ℝ) *
            ∑ p : Fin j.1 → α, ∑ x : α, h p x := by
          rw [Fintype.sum_prod_type]
  have hcard : Fintype.card (Fin t → α) =
      (Fintype.card (Fin j.1 → α) * Fintype.card α) * Fintype.card (Fin (t - 1 - j.1) → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  have ha0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp0 : (Fintype.card (Fin j.1 → α) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs0 : (Fintype.card (Fin (t - 1 - j.1) → α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, hcard, ← Finset.sum_div]
  push_cast
  field_simp

private lemma two_mul_sum_range_min {d m : ℕ} (hdm : d ≤ m) :
    2 * ∑ i ∈ Finset.range m, min d i + d * (d + 1) = 2 * m * d := by
  induction m, hdm using Nat.le_induction with
  | base =>
    have hid : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, i + n = n * n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; nlinarith
    have hcongr : ∑ i ∈ Finset.range d, min d i = ∑ i ∈ Finset.range d, i :=
      Finset.sum_congr rfl fun i hi => min_eq_right (Nat.le_of_lt (Finset.mem_range.mp hi))
    rw [hcongr]
    have := hid d; nlinarith
  | succ m hdm ih =>
    rw [Finset.sum_range_succ, min_eq_left hdm]; nlinarith

private lemma sum_min_induced_rank_eq {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    [Fintype (Equiv.Perm V)]
    (T : Finset V) (v : V) (d : ℕ) (hd : d ≤ (insert v T).card) :
    (∑ π : Equiv.Perm V,
      (min d (T.filter (fun u => π.symm u < π.symm v)).card : ℝ)) /
      (Fintype.card (Equiv.Perm V) : ℝ) =
      (d : ℝ) - (d : ℝ) * (d + 1) / (2 * ((insert v T).card : ℝ)) := by
  let S : Finset V := insert v T
  let rk : Equiv.Perm V → V → ℕ :=
    fun π x => (S.filter (fun y => π.symm y < π.symm x)).card
  have hT_eq : ∀ π : Equiv.Perm V,
      (T.filter (fun u => π.symm u < π.symm v)).card = rk π v := by
    intro π; dsimp only [rk, S]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hu, hlt⟩ => ⟨Or.inr hu, hlt⟩,
      fun ⟨h, hlt⟩ => h.elim (fun he => (lt_irrefl _ (he ▸ hlt)).elim) (fun hu => ⟨hu, hlt⟩)⟩
  have hsymm : ∀ x ∈ S, ∑ π : Equiv.Perm V, min d (rk π v) =
      ∑ π : Equiv.Perm V, min d (rk π x) := by
    intro x hx
    let σ : Equiv.Perm V := Equiv.swap v x
    have hσ_inv : ∀ z : V, σ (σ z) = z := Equiv.swap_apply_self v x
    have hσ_x : σ x = v := Equiv.swap_apply_right v x
    have hσ_mem : ∀ y ∈ S, σ y ∈ S := by
      intro y hy
      by_cases hyv : y = v
      · subst hyv; simpa [σ] using hx
      · by_cases hyx : y = x
        · subst hyx
          rw [show σ y = v from Equiv.swap_apply_right v y]
          exact Finset.mem_insert_self v T
        · rwa [Equiv.swap_apply_of_ne_of_ne hyv hyx]
    refine Finset.sum_bij (fun (π : Equiv.Perm V) _ => (π.trans σ : Equiv.Perm V))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro π₁ _ π₂ _ h; ext z; exact σ.injective (Equiv.congr_fun h z)
    · intro π _; exact ⟨π.trans σ, Finset.mem_univ _, by ext z; exact hσ_inv (π z)⟩
    · intro π _
      have htr : ∀ z : V, (π.trans σ).symm z = π.symm (σ z) := fun z => by
        rw [Equiv.symm_trans_apply]
        exact congrArg π.symm (Equiv.symm_swap v x ▸ rfl)
      congr 1; dsimp only [rk]
      refine Finset.card_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      · intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hσ_mem y hy.1, by rw [htr, htr, hσ_inv, hσ_x]; exact hy.2⟩
      · intro y hy
        simp only [Finset.mem_filter] at hy
        refine ⟨σ y, Finset.mem_filter.mpr ⟨hσ_mem y hy.1, ?_⟩, hσ_inv y⟩
        rw [htr, htr, hσ_x] at hy; exact hy.2
  have hpi_sum : ∀ π : Equiv.Perm V,
      ∑ x ∈ S, min d (rk π x) = ∑ i ∈ Finset.range S.card, min d i := by
    intro π
    have hinj : Set.InjOn (rk π) (S : Set V) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rcases lt_trichotomy (π.symm x₁) (π.symm x₂) with hlt | hsame | hgt
      · exfalso
        have : rk π x₁ < rk π x₂ := Finset.card_lt_card
          ⟨fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, lt_trans (Finset.mem_filter.mp hy).2 hlt⟩,
           fun hsub => lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx₁, hlt⟩))).2⟩
        omega
      · exact π.symm.injective hsame
      · exfalso
        have : rk π x₂ < rk π x₁ := Finset.card_lt_card
          ⟨fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, lt_trans (Finset.mem_filter.mp hy).2 hgt⟩,
           fun hsub => lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx₂, hgt⟩))).2⟩
        omega
    have hsub : S.image (rk π) ⊆ Finset.range S.card := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (Finset.card_lt_card
        ⟨Finset.filter_subset _ _, fun hle => lt_irrefl _ (Finset.mem_filter.mp (hle hx)).2⟩)
    have himg : S.image (rk π) = Finset.range S.card :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])
    rw [← himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  have hnat : S.card * ∑ π : Equiv.Perm V, min d (rk π v) =
      Fintype.card (Equiv.Perm V) * ∑ i ∈ Finset.range S.card, min d i := by
    calc S.card * ∑ π : Equiv.Perm V, min d (rk π v)
        = ∑ _x ∈ S, ∑ π : Equiv.Perm V, min d (rk π v) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ x ∈ S, ∑ π : Equiv.Perm V, min d (rk π x) := Finset.sum_congr rfl hsymm
      _ = ∑ π : Equiv.Perm V, ∑ x ∈ S, min d (rk π x) := Finset.sum_comm
      _ = ∑ _π : Equiv.Perm V, ∑ i ∈ Finset.range S.card, min d i :=
          Finset.sum_congr rfl (fun π _ => hpi_sum π)
      _ = Fintype.card (Equiv.Perm V) * ∑ i ∈ Finset.range S.card, min d i := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hnat2 : 2 * S.card * ∑ π : Equiv.Perm V, min d (rk π v) +
      Fintype.card (Equiv.Perm V) * (d * (d + 1)) =
      Fintype.card (Equiv.Perm V) * (2 * S.card * d) := by
    have hr := two_mul_sum_range_min (m := S.card) hd
    calc 2 * S.card * ∑ π : Equiv.Perm V, min d (rk π v) +
            Fintype.card (Equiv.Perm V) * (d * (d + 1))
        = 2 * (S.card * ∑ π : Equiv.Perm V, min d (rk π v)) +
            Fintype.card (Equiv.Perm V) * (d * (d + 1)) := by ring
      _ = Fintype.card (Equiv.Perm V) *
            (2 * ∑ i ∈ Finset.range S.card, min d i + d * (d + 1)) := by rw [hnat]; ring
      _ = Fintype.card (Equiv.Perm V) * (2 * S.card * d) := by rw [hr]
  have hreal : (2 : ℝ) * (S.card : ℝ) * ∑ π : Equiv.Perm V, (min d (rk π v) : ℝ) +
      (Fintype.card (Equiv.Perm V) : ℝ) * ((d : ℝ) * (d + 1)) =
      (Fintype.card (Equiv.Perm V) : ℝ) * (2 * (S.card : ℝ) * d) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hnat2; push_cast at h; exact h
  have hsum_eq : ∑ π : Equiv.Perm V,
      (min d (T.filter (fun u => π.symm u < π.symm v)).card : ℝ) =
      ∑ π : Equiv.Perm V, (min d (rk π v) : ℝ) :=
    Finset.sum_congr rfl fun π _ => by rw [hT_eq π]
  have hSpos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v T⟩)
  have h2S0 : (2 : ℝ) * (S.card : ℝ) ≠ 0 := by positivity
  have hP0 : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum_eq]
  change _ / _ = (d : ℝ) - (d : ℝ) * (d + 1) / (2 * (S.card : ℝ))
  rw [div_eq_iff hP0]
  apply mul_left_cancel₀ h2S0
  calc (2 : ℝ) * (S.card : ℝ) * ∑ π : Equiv.Perm V, (min d (rk π v) : ℝ)
      = (Fintype.card (Equiv.Perm V) : ℝ) * (2 * (S.card : ℝ) * d) -
          (Fintype.card (Equiv.Perm V) : ℝ) * ((d : ℝ) * (d + 1)) := by linarith
    _ = (2 : ℝ) * (S.card : ℝ) *
          (((d : ℝ) - (d : ℝ) * (d + 1) / (2 * (S.card : ℝ))) *
            (Fintype.card (Equiv.Perm V) : ℝ)) := by field_simp

theorem claim33_exists_witness {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (outN : V → Finset V) (hout_irrefl : ∀ v, v ∉ outN v)
    (hout_deg : ∀ v, 5 * t * d * (d + 1) ≤ (outN v).card)
    (removed : (V → Bool) → ∀ j : Fin t, (Fin j.1 → Equiv.Perm V) → V → Finset V)
    (_hrem_sub : ∀ ω j hist v, removed ω j hist v ⊆ outN v ∩ randomSubset ω)
    (hrem_card : ∀ ω j hist v, (removed ω j hist v).card ≤ t * d) :
    let layerCnt : (V → Bool) → (Fin t → Equiv.Perm V) → Fin t → V → ℕ :=
      fun ω π j v =>
        if ω v = true then
          min d (((outN v ∩ randomSubset ω) \
            removed ω j (fun i => π ⟨i.1, Nat.lt_trans i.2 j.2⟩) v).filter
              (fun u => (π j).symm u < (π j).symm v)).card
        else 0
    let outCnt : (V → Bool) → V → ℕ :=
      fun ω w => if ω w = false then min (t * d) (outN w ∩ randomSubset ω).card else 0
    let totalEdges : (V → Bool) → (Fin t → Equiv.Perm V) → ℕ :=
      fun ω π => (∑ j : Fin t, ∑ v : V, layerCnt ω π j v) + ∑ w : V, outCnt ω w
    ∃ x : (V → Bool) × (Fin t → Equiv.Perm V),
      2 * t * d * Fintype.card V ≤ 2 * totalEdges x.1 x.2 + (randomSubset x.1)ᶜ.card := by
  intro layerCnt outCnt totalEdges
  let Ω := (V → Bool) × (Fin t → Equiv.Perm V)
  let k : ℕ := 5 * d * (d + 1)
  let η : ℝ := 9 / 20
  let c_exp : ℝ := (81 / 320 : ℝ) * t * d * (d + 1)
  let r : ℝ := (11 / 8 : ℝ) * d * (d + 1)
  let thr : ℝ := (t : ℝ) * (r - d)
  let lb : ℝ := (d : ℝ) - (d : ℝ) * (d + 1) / (2 * thr)
  let N_Ω : ℝ := (Fintype.card Ω : ℝ)
  let indOut : (V → Bool) → V → ℕ := fun ω v => if ω v = false then 1 else 0
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have htk : 0 < t * k :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have hη0 : (0 : ℝ) ≤ η := by dsimp only [η]; norm_num
  have hη1 : η ≤ 1 := by dsimp only [η]; norm_num
  have hNpos : (0 : ℝ) < N_Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hrd_ge_d : (d : ℝ) ≤ r - d := by dsimp only [r]; nlinarith
  have hd_le_thr : (d : ℝ) ≤ thr := by
    dsimp only [thr]
    calc (d : ℝ) = 1 * (d : ℝ) := (one_mul _).symm
      _ ≤ (t : ℝ) * (d : ℝ) := by nlinarith
      _ ≤ (t : ℝ) * (r - d) := by nlinarith
  have h2thr_pos : (0 : ℝ) < 2 * thr := by linarith
  obtain ⟨h_id1, h_id2, htd_le, hlb0⟩ := claim33_parameter_identities d t hd ht
  have h_eta_prod : (1 - η) * (t * k : ℝ) / 2 = (t : ℝ) * r := by
    dsimp only [η, k, r]; push_cast at h_id1 ⊢; rw [← h_id1]
  have h_exp_arg : -η ^ 2 * (t * k : ℝ) / 4 = -c_exp := by
    dsimp only [η, k, c_exp]; push_cast at h_id2 ⊢; linarith
  have avg_fst : ∀ g : (V → Bool) → ℝ,
      (∑ x : Ω, g x.1) / N_Ω = (∑ ω : V → Bool, g ω) / (Fintype.card (V → Bool) : ℝ) := by
    intro g; rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [N_Ω, Ω]; rw [Fintype.card_prod, Nat.cast_mul]
    have hB0 : (Fintype.card (V → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hP0 : (Fintype.card (Fin t → Equiv.Perm V) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  have hcompl_card : ∀ ω : V → Bool, (randomSubset ω)ᶜ.card = ∑ v : V, indOut ω v := by
    intro ω
    have heq : (randomSubset ω)ᶜ = Finset.univ.filter (fun v : V => ω v = false) := by
      ext v; simp [mem_randomSubset_iff]
    rw [heq, Finset.card_filter]
  have hv_bound : ∀ v : V,
      N_Ω * ((2 * t * d : ℕ) : ℝ) ≤
        2 * ((∑ x : Ω, ∑ j : Fin t, (layerCnt x.1 x.2 j v : ℝ)) +
            ∑ x : Ω, (outCnt x.1 v : ℝ)) +
          ∑ x : Ω, (indOut x.1 v : ℝ) := by
    intro v
    have hout_deg' : t * k ≤ (outN v).card := by
      calc t * k = 5 * t * d * (d + 1) := by dsimp only [k]; ring
        _ ≤ (outN v).card := hout_deg v
    have h_in_layer : ∀ j : Fin t,
        (∑ x : Ω, (layerCnt x.1 x.2 j v : ℝ)) / N_Ω ≥
          (1 / 2 : ℝ) * (1 - Real.exp (-c_exp)) * lb := by
      intro j
      let f : (V → Bool) × (Fin j.1 → Equiv.Perm V) → ℝ := fun h =>
        (∑ σ : Equiv.Perm V,
          if h.1 v = true then
            (min d (((outN v ∩ randomSubset h.1) \ removed h.1 j h.2 v).filter
              (fun u => σ.symm u < σ.symm v)).card : ℝ)
          else 0) / (Fintype.card (Equiv.Perm V) : ℝ)
      have hrew : (∑ x : Ω, (layerCnt x.1 x.2 j v : ℝ)) / N_Ω =
          (∑ h : (V → Bool) × (Fin j.1 → Equiv.Perm V), f h) /
            (Fintype.card ((V → Bool) × (Fin j.1 → Equiv.Perm V)) : ℝ) := by
        calc (∑ x : Ω, (layerCnt x.1 x.2 j v : ℝ)) / N_Ω
            = (∑ ω : V → Bool, ∑ π : Fin t → Equiv.Perm V, (layerCnt ω π j v : ℝ)) /
                ((Fintype.card (Fin t → Equiv.Perm V) : ℝ) * (Fintype.card (V → Bool) : ℝ)) := by
              rw [Fintype.sum_prod_type]; dsimp only [N_Ω, Ω]
              rw [Fintype.card_prod, Nat.cast_mul, mul_comm]
          _ = (∑ ω : V → Bool,
                (∑ π : Fin t → Equiv.Perm V, (layerCnt ω π j v : ℝ)) /
                  (Fintype.card (Fin t → Equiv.Perm V) : ℝ)) /
                (Fintype.card (V → Bool) : ℝ) := by rw [← Finset.sum_div, div_div]
          _ = (∑ ω : V → Bool,
                (∑ hist : Fin j.1 → Equiv.Perm V, f (ω, hist)) /
                  (Fintype.card (Fin j.1 → Equiv.Perm V) : ℝ)) /
                (Fintype.card (V → Bool) : ℝ) := by
              refine congrArg (· / (Fintype.card (V → Bool) : ℝ)) ?_
              refine Finset.sum_congr rfl fun ω _ => ?_
              let hfn : (Fin j.1 → Equiv.Perm V) → Equiv.Perm V → ℝ := fun hist σ =>
                if ω v = true then
                  (min d (((outN v ∩ randomSubset ω) \ removed ω j hist v).filter
                    (fun u => σ.symm u < σ.symm v)).card : ℝ) else 0
              have hstep : (∑ π : Fin t → Equiv.Perm V, (layerCnt ω π j v : ℝ)) /
                  (Fintype.card (Fin t → Equiv.Perm V) : ℝ) =
                  (∑ hist : Fin j.1 → Equiv.Perm V,
                    (∑ σ : Equiv.Perm V, hfn hist σ) / (Fintype.card (Equiv.Perm V) : ℝ)) /
                  (Fintype.card (Fin j.1 → Equiv.Perm V) : ℝ) :=
                avg_finTuple_of_prefix_cur j (fun π => (layerCnt ω π j v : ℝ)) hfn
                  (fun π => by dsimp only [layerCnt, hfn]; split_ifs <;> simp)
              rw [hstep]
          _ = (∑ ω : V → Bool, ∑ hist : Fin j.1 → Equiv.Perm V, f (ω, hist)) /
                ((Fintype.card (Fin j.1 → Equiv.Perm V) : ℝ) * (Fintype.card (V → Bool) : ℝ)) := by
              rw [← Finset.sum_div, div_div]
          _ = (∑ h : (V → Bool) × (Fin j.1 → Equiv.Perm V), f h) /
                (Fintype.card ((V → Bool) × (Fin j.1 → Equiv.Perm V)) : ℝ) := by
              rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm]
      have hf : ∀ h, 0 ≤ f h := fun h =>
        div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Nat.cast_nonneg _)
      have hQ := history_Q_unconditional_lower_bound j.1 v (outN v) (hout_irrefl v)
        t k htk hout_deg' η lb hη0 hη1 hlb0 f hf (by
          rw [ge_iff_le]
          refine le_trans (le_of_eq ((Finset.sum_const lb).trans (nsmul_eq_mul _ lb)).symm) ?_
          refine Finset.sum_le_sum fun h hh => ?_
          simp only [Set.mem_toFinset, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true] at hh
          rcases hh with ⟨hv_true, hcard_gt⟩
          let T : Finset V := (outN v ∩ randomSubset h.1) \ removed h.1 j h.2 v
          have hT_nat : (outN v ∩ randomSubset h.1).card ≤
              T.card + (removed h.1 j h.2 v).card :=
            le_trans (Finset.card_le_card fun u hu => by
              by_cases hur : u ∈ removed h.1 j h.2 v
              · exact Finset.mem_union_right _ hur
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hur⟩))
              (Finset.card_union_le _ _)
          have hT_real : thr ≤ (T.card : ℝ) := by
            have h1 : ((outN v ∩ randomSubset h.1).card : ℝ) ≤
                (T.card : ℝ) + ((removed h.1 j h.2 v).card : ℝ) := by exact_mod_cast hT_nat
            have h2 : ((removed h.1 j h.2 v).card : ℝ) ≤ (t : ℝ) * d := by
              exact_mod_cast hrem_card h.1 j h.2 v
            have h3 : (t : ℝ) * r < ((outN v ∩ randomSubset h.1).card : ℝ) := by
              rw [← h_eta_prod]; exact hcard_gt
            have hthr_eq : thr = (t : ℝ) * r - (t : ℝ) * d := by dsimp only [thr]; ring
            linarith
          have hT_ins : (T.card : ℝ) ≤ ((insert v T).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.subset_insert v T)
          have hd_le_ins : d ≤ (insert v T).card := by
            exact_mod_cast (show (d : ℝ) ≤ ((insert v T).card : ℝ) by linarith)
          have hf_eq : f h = (d : ℝ) - (d : ℝ) * (d + 1) / (2 * ((insert v T).card : ℝ)) := by
            have hf' : f h = (∑ σ : Equiv.Perm V,
                (min d (T.filter (fun u => σ.symm u < σ.symm v)).card : ℝ)) /
                (Fintype.card (Equiv.Perm V) : ℝ) := by
              dsimp only [f, T]; simp only [if_pos hv_true]
            rw [hf']; exact sum_min_induced_rank_eq T v d hd_le_ins
          rw [hf_eq]; dsimp only [lb]
          have hfrac : (d : ℝ) * (d + 1) / (2 * ((insert v T).card : ℝ)) ≤
              (d : ℝ) * (d + 1) / (2 * thr) :=
            div_le_div_of_nonneg_left (by positivity) h2thr_pos (by linarith)
          linarith)
      rw [hrew, ← h_exp_arg]; exact hQ
    have h_in_v : (∑ x : Ω, ∑ j : Fin t, (layerCnt x.1 x.2 j v : ℝ)) / N_Ω ≥
        (t : ℝ) * (1 / 2 : ℝ) * (1 - Real.exp (-c_exp)) * lb := by
      rw [Finset.sum_comm, Finset.sum_div]
      calc (t : ℝ) * (1 / 2 : ℝ) * (1 - Real.exp (-c_exp)) * lb
          = ∑ _j : Fin t, (1 / 2 : ℝ) * (1 - Real.exp (-c_exp)) * lb := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ j : Fin t, (∑ x : Ω, (layerCnt x.1 x.2 j v : ℝ)) / N_Ω :=
            Finset.sum_le_sum fun j _ => h_in_layer j
    have h_out_v : (∑ x : Ω, (outCnt x.1 v : ℝ)) / N_Ω ≥
        (1 / 2 : ℝ) * (1 - Real.exp (-c_exp)) * ((t * d : ℕ) : ℝ) := by
      classical
      rw [avg_fst (fun ω => (outCnt ω v : ℝ))]
      let A : Finset (V → Bool) := Finset.univ.filter fun ω =>
        ω v = false ∧ ((1 - η) * (t * k : ℝ) / 2) < ((outN v ∩ randomSubset ω).card : ℝ)
      have hsum_A : (A.card : ℝ) * ((t * d : ℕ) : ℝ) ≤ ∑ ω : V → Bool, (outCnt ω v : ℝ) := by
        calc (A.card : ℝ) * ((t * d : ℕ) : ℝ)
            = ∑ _ω ∈ A, ((t * d : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ ω ∈ A, (outCnt ω v : ℝ) := Finset.sum_le_sum fun ω hω => by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hω
              have hgt : (t : ℝ) * r < ((outN v ∩ randomSubset ω).card : ℝ) := by
                rw [← h_eta_prod]; exact hω.2
              have htd_nat : t * d ≤ (outN v ∩ randomSubset ω).card :=
                Nat.cast_le.mp (le_trans htd_le (le_of_lt hgt))
              dsimp only [outCnt]; rw [if_pos hω.1, min_eq_left htd_nat]
          _ ≤ ∑ ω : V → Bool, (outCnt ω v : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have hprob : (A.card : ℝ) / (Fintype.card (V → Bool) : ℝ) ≥
          (1 / 2 : ℝ) * (1 - Real.exp (-c_exp)) := by
        have hfb := fairBits_outside_Q_lower_bound v (outN v) (hout_irrefl v)
          t k htk hout_deg' η hη0 hη1
        rw [fairBitsMeasure_real_eq_card_ratio, ncard_setOf_eq_filter_card, h_exp_arg] at hfb
        convert hfb using 1
      have hBpos : (0 : ℝ) < (Fintype.card (V → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      calc (1 / 2 : ℝ) * (1 - Real.exp (-c_exp)) * ((t * d : ℕ) : ℝ)
          ≤ ((A.card : ℝ) / (Fintype.card (V → Bool) : ℝ)) * ((t * d : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)
        _ = ((A.card : ℝ) * ((t * d : ℕ) : ℝ)) / (Fintype.card (V → Bool) : ℝ) := by ring
        _ ≤ (∑ ω : V → Bool, (outCnt ω v : ℝ)) / (Fintype.card (V → Bool) : ℝ) :=
            div_le_div_of_nonneg_right hsum_A hBpos.le
    have h_compl_v : (∑ x : Ω, (indOut x.1 v : ℝ)) / N_Ω = (1 / 2 : ℝ) := by
      rw [avg_fst (fun ω => (indOut ω v : ℝ))]
      have hsum_ind : ∑ ω : V → Bool, (indOut ω v : ℝ) =
          ((Finset.univ.filter (fun ω : V → Bool => ω v = false)).card : ℝ) := by
        simp only [indOut, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole]
      rw [hsum_ind, ← ncard_setOf_eq_filter_card, ← fairBitsMeasure_real_eq_card_ratio]
      exact outsideU_prob_eq_half v
    let s_in : ℝ := ∑ x : Ω, ∑ j : Fin t, (layerCnt x.1 x.2 j v : ℝ)
    let s_out : ℝ := ∑ x : Ω, (outCnt x.1 v : ℝ)
    let s_compl : ℝ := ∑ x : Ω, (indOut x.1 v : ℝ)
    have hscore_v := claim33_vertex_score_ge_two_td d t hd ht
      (s_in / N_Ω) (s_out / N_Ω) h_in_v h_out_v
    have hdiv : ((2 * t * d : ℕ) : ℝ) ≤ (2 * (s_in + s_out) + s_compl) / N_Ω := by
      calc ((2 * t * d : ℕ) : ℝ)
          ≤ 2 * (s_in / N_Ω + s_out / N_Ω) + (1 / 2 : ℝ) := hscore_v
        _ = 2 * (s_in / N_Ω + s_out / N_Ω) + s_compl / N_Ω := by rw [h_compl_v]
        _ = (2 * (s_in + s_out) + s_compl) / N_Ω := by ring
    rw [mul_comm]; exact (le_div_iff₀ hNpos).mp hdiv
  let score : Ω → ℕ := fun x => 2 * totalEdges x.1 x.2 + (randomSubset x.1)ᶜ.card
  have hsum_v := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ => hv_bound v
  have hlhs : ∑ _v : V, N_Ω * ((2 * t * d : ℕ) : ℝ) =
      N_Ω * ((2 * t * d * Fintype.card V : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring
  have hrhs : ∑ v : V,
        (2 * ((∑ x : Ω, ∑ j : Fin t, (layerCnt x.1 x.2 j v : ℝ)) +
            ∑ x : Ω, (outCnt x.1 v : ℝ)) +
          ∑ x : Ω, (indOut x.1 v : ℝ)) = ∑ x : Ω, (score x : ℝ) := by
    have hA : ∑ v : V, ∑ x : Ω, ∑ j : Fin t, (layerCnt x.1 x.2 j v : ℝ) =
        ∑ x : Ω, ∑ j : Fin t, ∑ v : V, (layerCnt x.1 x.2 j v : ℝ) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hB : ∑ v : V, ∑ x : Ω, (outCnt x.1 v : ℝ) =
        ∑ x : Ω, ∑ v : V, (outCnt x.1 v : ℝ) := Finset.sum_comm
    have hC : ∑ v : V, ∑ x : Ω, (indOut x.1 v : ℝ) =
        ∑ x : Ω, ((randomSubset x.1)ᶜ.card : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [hcompl_card x.1, Nat.cast_sum]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      hA, hB, hC, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by dsimp only [score, totalEdges]; push_cast; ring
  have hsum_nat : Fintype.card Ω * (2 * t * d * Fintype.card V) ≤ ∑ x : Ω, score x :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul, Nat.cast_sum]; rw [hlhs, hrhs] at hsum_v; exact hsum_v)
  by_contra hno
  have hlt : ∑ x : Ω, score x < Fintype.card Ω * (2 * t * d * Fintype.card V) := by
    calc ∑ x : Ω, score x
        < ∑ _x : Ω, (2 * t * d * Fintype.card V) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun x _ => Nat.lt_of_not_ge fun hx => hno ⟨x, hx⟩
      _ = Fintype.card Ω * (2 * t * d * Fintype.card V) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-! ### Part B: Full Lemma 3.1 + Lemma 2.2 + Theorem 1.6 Reduction Bundle -/

structure MatroidUnionPackingSystem.{v} (d t : ℕ) where
  M : (W : Type v) → [Fintype W] → [DecidableEq W] → Matroid (Sym2 W)
  ground_univ : ∀ (W : Type v) [Fintype W] [DecidableEq W], (M W).E = Set.univ
  rank_upper : ∀ (W : Type v) [Fintype W] [DecidableEq W] (E : Finset (Sym2 W)),
    d ≤ Fintype.card W →
    (M W).eRk (E : Set (Sym2 W)) + ((t * rigidityDeficit d : ℕ) : ℕ∞) ≤
      ((t * d * Fintype.card W : ℕ) : ℕ∞)
  complete_full_rank : ∀ (W : Type v) [Fintype W] [DecidableEq W],
    2 * t * d ≤ Fintype.card W →
    (M W).eRk ((⊤ : SimpleGraph W).edgeFinset : Set (Sym2 W)) +
      ((t * rigidityDeficit d : ℕ) : ℕ∞) =
      ((t * d * Fintype.card W : ℕ) : ℕ∞)
  zero_ext_rank : ∀ (W : Type v) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (z : W),
    t * d ≤ G.degree z →
    (M W).eRk (withoutVertex G.edgeFinset z : Set (Sym2 W)) + ((t * d : ℕ) : ℕ∞) ≤
      (M W).eRk (G.edgeFinset : Set (Sym2 W))
  edge_split : ∀ (W : Type v) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (z a b : W),
    G.Adj a z → G.Adj z b → a ≠ b → t * d + 1 ≤ G.degree z →
    ∀ I : Finset (Sym2 W),
      I ⊆ insert s(a, b) (withoutVertex G.edgeFinset z) →
      s(a, b) ∈ I →
      (M W).Indep (I : Set (Sym2 W)) →
      ∃ J : Finset (Sym2 W), J ⊆ G.edgeFinset ∧ (M W).Indep (J : Set (Sym2 W)) ∧
        I.card + t * d ≤ J.card
  fillDelete_rank_transfer : ∀ (W : Type v) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (z : W) [DecidableRel (fillDelete G z).Adj],
    (M {x : W // x ≠ z}).eRk ((fillDelete G z).edgeFinset : Set (Sym2 {x : W // x ≠ z})) =
      (M W).eRk (((fillDelete G z).edgeFinset.image (Sym2.map Subtype.val)) : Set (Sym2 W))
  exists_witness_of_min_deg : ∀ (W : Type v) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj],
    (∀ x : W, 10 * t * d * (d + 1) ≤ G.degree x) →
    ∃ F : Finset (Sym2 W), ∃ U : Finset W,
      F ⊆ G.edgeFinset ∧
      (M W).Indep (F : Set (Sym2 W)) ∧
      2 * t * d * Fintype.card W ≤ 2 * F.card + Uᶜ.card ∧
      ∀ w ∈ Uᶜ, F.card ≤ (withoutVertex F w).card + t * d

private lemma rigidityDeficit_pos (d : ℕ) (hd : 3 ≤ d) : 0 < rigidityDeficit d := by
  unfold rigidityDeficit
  first
  | exact Nat.div_pos (by nlinarith) (by decide)
  | exact Nat.choose_pos (by omega)
  | (have hd0 : d ≠ 0 := by omega
     simp [hd0]
     exact Nat.div_pos (by nlinarith) (by decide))

private lemma mem_withoutVertex_iff {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (z : V) (e : Sym2 V) :
    e ∈ withoutVertex E z ↔ e ∈ E ∧ z ∉ e := by
  simp [withoutVertex]

private lemma fillDelete_adj_of_adj {V : Type*} (G : SimpleGraph V) (z : V)
    {a b : V} (hab : G.Adj a b) (ha : a ≠ z) (hb : b ≠ z) :
    (fillDelete G z).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hne : (⟨a, ha⟩ : {v : V // v ≠ z}) ≠ ⟨b, hb⟩ := fun h =>
    G.ne_of_adj hab (congrArg Subtype.val h)
  have hne' : a ≠ b := G.ne_of_adj hab
  have hba : G.Adj b a := (G.adj_comm _ _).mp hab
  simp [fillDelete, SimpleGraph.induce, hab, hba, hne, hne.symm, hne', hne'.symm]

private lemma fillDelete_adj_cases {V : Type*} (G : SimpleGraph V) (z : V)
    {a b : {v : V // v ≠ z}} (hadj : (fillDelete G z).Adj a b) :
    G.Adj a.1 b.1 ∨ (G.Adj a.1 z ∧ G.Adj z b.1) := by
  by_cases hab : G.Adj a.1 b.1
  · exact Or.inl hab
  · right
    have hba : ¬G.Adj b.1 a.1 := fun h => hab ((G.adj_comm _ _).mp h)
    have hza : G.Adj z a.1 → G.Adj a.1 z := (G.adj_comm _ _).mp
    have hbz : G.Adj b.1 z → G.Adj z b.1 := (G.adj_comm _ _).mp
    simp [fillDelete, SimpleGraph.induce, hab, hba] at hadj
    tauto

theorem lemma31_rank_drop {d t : ℕ} (hd : 3 ≤ d) (ht : 2 ≤ t)
    (S : MatroidUnionPackingSystem.{u} d t)
    (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hmin : ∀ v : W, 10 * t * d * (d + 1) ≤ G.degree v)
    (hcard : d ≤ Fintype.card W) :
    ∃ z : W,
      (S.M W).eRk (G.edgeFinset : Set (Sym2 W)) =
        (S.M W).eRk (withoutVertex G.edgeFinset z : Set (Sym2 W)) + ((t * d : ℕ) : ℕ∞) := by
  obtain ⟨F, U, hFG, hInd, hWit, hDeg⟩ := S.exists_witness_of_min_deg W G hmin
  have hC : 0 < t * rigidityDeficit d := Nat.mul_pos (by omega) (rigidityDeficit_pos d hd)
  have htd_le_k : t * d ≤ 10 * t * d * (d + 1) := by
    calc t * d = (t * d) * 1 := (mul_one _).symm
      _ ≤ (t * d) * (10 * (d + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 10 * t * d * (d + 1) := by ring
  obtain ⟨w, _, hdrop⟩ := rank_drop_of_witness (S.M W) G.edgeFinset F Uᶜ
    (t * d * Fintype.card W) (t * rigidityDeficit d) (t * d)
    hC hFG hInd
    (S.rank_upper W G.edgeFinset hcard)
    (by simpa only [mul_assoc] using hWit) hDeg
    (fun w _ => S.zero_ext_rank W G w (le_trans htd_le_k (hmin w)))
  exact ⟨w, hdrop⟩

theorem lemma22_fill_clique_rank_eq {d t : ℕ} (S : MatroidUnionPackingSystem.{u} d t)
    (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (z : W) [DecidableRel (fillDelete G z).Adj]
    (hdeg : t * d + 1 ≤ G.degree z)
    (hdrop : (S.M W).eRk (G.edgeFinset : Set (Sym2 W)) =
      (S.M W).eRk (withoutVertex G.edgeFinset z : Set (Sym2 W)) + ((t * d : ℕ) : ℕ∞)) :
    (S.M W).eRk (withoutVertex G.edgeFinset z : Set (Sym2 W)) =
      (S.M W).eRk (((fillDelete G z).edgeFinset.image (Sym2.map Subtype.val)) : Set (Sym2 W)) := by
  refine rank_fill_eq (S.M W) _ _ ?_ ?_
  · intro e he
    rw [Finset.mem_coe, mem_withoutVertex_iff] at he
    rcases he with ⟨heG, hze⟩
    rw [SimpleGraph.mem_edgeFinset] at heG
    rw [Finset.mem_coe, Finset.mem_image]
    revert heG hze
    refine Sym2.ind (fun a b heG hze => ?_) e
    rw [SimpleGraph.mem_edgeSet] at heG
    have haz : a ≠ z := fun h => hze (h ▸ Sym2.mem_mk_left a b)
    have hbz : b ≠ z := fun h => hze (h ▸ Sym2.mem_mk_right a b)
    refine ⟨s(⟨a, haz⟩, ⟨b, hbz⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact fillDelete_adj_of_adj G z heG haz hbz
  · intro e he
    rw [Finset.mem_coe, Finset.mem_image] at he
    rcases he with ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he'
    revert he'
    refine Sym2.ind (fun a b he' => ?_) e'
    rcases a with ⟨a, haz⟩
    rcases b with ⟨b, hbz⟩
    rw [SimpleGraph.mem_edgeSet] at he'
    have hab_ne : a ≠ b := fun h => (fillDelete G z).ne_of_adj he' (Subtype.ext h)
    have hcases := fillDelete_adj_cases G z he'
    change s(a, b) ∈ (S.M W).closure (withoutVertex G.edgeFinset z : Set (Sym2 W))
    rcases hcases with hab | ⟨ha_z, hz_b⟩
    · refine (S.M W).subset_closure (withoutVertex G.edgeFinset z : Set (Sym2 W))
        (by rw [S.ground_univ]; exact Set.subset_univ _) ?_
      rw [Finset.mem_coe, mem_withoutVertex_iff]
      refine ⟨by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hab, ?_⟩
      rw [Sym2.mem_iff]
      rintro (rfl | rfl)
      · exact haz rfl
      · exact hbz rfl
    · exact mem_closure_of_rank_drop_and_split (S.M W) G.edgeFinset
        (withoutVertex G.edgeFinset z) s(a, b) (t * d)
        (by rw [S.ground_univ]; trivial)
        hdrop
        (S.edge_split W G z a b ha_z hz_b hab_ne hdeg)

private lemma card_ge_of_isVertexKConnected {W : Type*} [Fintype W]
    (G : SimpleGraph W) (k : ℕ) (hk : 0 < k) (hG : IsVertexKConnected G k) :
    k + 1 ≤ Fintype.card W := by
  classical
  by_cases hne : Nonempty W
  · obtain ⟨z⟩ := hne
    have hdeg : k ≤ G.degree z := min_degree_of_connected G k hG z
    have hsub : G.neighborFinset z ⊆ Finset.univ.erase z := fun w hw =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G z w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hle : G.degree z ≤ Fintype.card W - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc (G.neighborFinset z).card
          ≤ (Finset.univ.erase z).card := Finset.card_le_card hsub
        _ = Fintype.card W - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨z⟩
    omega
  · exfalso
    haveI : IsEmpty W := not_nonempty_iff.mp hne
    have h0 : Fintype.card W = 0 := Fintype.card_eq_zero
    first
    | (rcases hG with ⟨h1, _⟩
       first
       | omega
       | (simp [h0] at h1; done)
       | (simp [h0] at h1; omega)
       | exact isEmptyElim (Classical.choice h1.nonempty))
    | (rcases hG with ⟨_, h2⟩
       exact isEmptyElim (Classical.choice (h2 ∅ (by simp [hk])).nonempty).val)
    | exact isEmptyElim (Classical.choice (hG ∅ (by simp [hk])).nonempty).val

private def IsFullRank {d t : ℕ} (S : MatroidUnionPackingSystem.{u} d t)
    (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] : Prop :=
  (S.M W).eRk (G.edgeFinset : Set (Sym2 W)) + ((t * rigidityDeficit d : ℕ) : ℕ∞) =
    ((t * d * Fintype.card W : ℕ) : ℕ∞)

private lemma isFullRank_congr {d t : ℕ} (S : MatroidUnionPackingSystem.{u} d t)
    {W : Type u} (f₁ f₂ : Fintype W) (e₁ e₂ : DecidableEq W) (G : SimpleGraph W)
    (r₁ r₂ : DecidableRel G.Adj)
    (h : @IsFullRank d t S W f₁ e₁ G r₁) : @IsFullRank d t S W f₂ e₂ G r₂ := by
  obtain rfl := Subsingleton.elim f₁ f₂
  obtain rfl := Subsingleton.elim e₁ e₂
  obtain rfl := Subsingleton.elim r₁ r₂
  exact h

private def HasFullRank {d t : ℕ} (S : MatroidUnionPackingSystem.{u} d t)
    (W : Type u) [Fintype W] (G : SimpleGraph W) : Prop :=
  ∃ (_ : DecidableEq W) (_ : DecidableRel G.Adj), IsFullRank S W G

private lemma theorem16_rank_eRk_congr {d t : ℕ} (S : MatroidUnionPackingSystem.{u} d t)
    {W : Type u} (f1 f2 : Fintype W) (e1 e2 : DecidableEq W)
    (s1 s2 : Set (Sym2 W)) (hs : s1 = s2) :
    @Matroid.eRk _ (@MatroidUnionPackingSystem.M d t S W f1 e1) s1 =
    @Matroid.eRk _ (@MatroidUnionPackingSystem.M d t S W f2 e2) s2 := by
  obtain rfl := Subsingleton.elim f1 f2
  obtain rfl := Subsingleton.elim e1 e2
  rw [hs]

private lemma theorem16_lift {d t : ℕ} (hd : 3 ≤ d) (ht : 2 ≤ t)
    (S : MatroidUnionPackingSystem.{u} d t)
    (W' : Type u) [Fintype W'] [DecidableEq W'] (G' : SimpleGraph W')
    (hGk : IsVertexKConnected G' (10 * t * d * (d + 1))) :
    ∃ z : W', HasFullRank S {v : W' // v ≠ z} (fillDelete G' z) → HasFullRank S W' G' := by
  classical
  let k : ℕ := 10 * t * d * (d + 1)
  have hk_pos : 0 < k :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have h2td_le_k : 2 * t * d ≤ k := by
    calc 2 * t * d = (t * d) * 2 := by ring
      _ ≤ (t * d) * (10 * (d + 1)) := Nat.mul_le_mul_left (t * d) (by omega)
      _ = k := by dsimp only [k]; ring
  have hd_le_k : d ≤ k := by
    calc d = d * 1 := (mul_one d).symm
      _ ≤ d * (10 * t * (d + 1)) := Nat.mul_le_mul_left d (by nlinarith)
      _ = k := by dsimp only [k]; ring
  have htd1_le_k : t * d + 1 ≤ k := by
    have htd_pos : 1 ≤ t * d := Nat.mul_pos (by omega) (by omega)
    linarith [h2td_le_k]
  have hmin : ∀ v : W', 10 * t * d * (d + 1) ≤ G'.degree v :=
    fun v => min_degree_of_connected G' k hGk v
  have hcard : k + 1 ≤ Fintype.card W' := card_ge_of_isVertexKConnected G' k hk_pos hGk
  obtain ⟨z, hdrop⟩ := lemma31_rank_drop hd ht S W' G' hmin (by omega)
  refine ⟨z, fun hih => ?_⟩
  obtain ⟨ez, rz, hih_full⟩ := hih
  have hih_eq : (S.M {v : W' // v ≠ z}).eRk
        ((fillDelete G' z).edgeFinset : Set (Sym2 {v : W' // v ≠ z})) +
        ((t * rigidityDeficit d : ℕ) : ℕ∞) =
        ((t * d * Fintype.card {v : W' // v ≠ z} : ℕ) : ℕ∞) :=
    isFullRank_congr S inferInstance inferInstance ez inferInstance (fillDelete G' z) rz inferInstance
      hih_full
  have hfill := lemma22_fill_clique_rank_eq S W' G' z (le_trans htd1_le_k (hmin z)) hdrop
  have htrans := S.fillDelete_rank_transfer W' G' z
  have htrans_eq : (S.M {v : W' // v ≠ z}).eRk
      ((fillDelete G' z).edgeFinset : Set (Sym2 {v : W' // v ≠ z})) =
      (S.M W').eRk (Finset.image (Sym2.map Subtype.val) (fillDelete G' z).edgeFinset : Set (Sym2 W')) := by
    rw [← htrans]
    exact theorem16_rank_eRk_congr S _ _ _ _ _ _ (by ext e; simp)
  have hcard_sub : Fintype.card {v : W' // v ≠ z} + 1 = Fintype.card W' := by
    have hsub_eq : Fintype.card {v : W' // v ≠ z} =
        (Finset.univ.filter (fun v : W' => v ≠ z)).card :=
      Fintype.card_subtype (fun v : W' => v ≠ z)
    have hfilt_eq : Finset.univ.filter (fun v : W' => v ≠ z) = Finset.univ.erase z := by
      ext v; simp
    rw [hsub_eq, hfilt_eq, Finset.card_erase_add_one (Finset.mem_univ z), Finset.card_univ]
  refine ⟨inferInstance, inferInstance, ?_⟩
  dsimp only [IsFullRank]
  calc (S.M W').eRk (G'.edgeFinset : Set (Sym2 W')) + ((t * rigidityDeficit d : ℕ) : ℕ∞)
      = ((S.M W').eRk (withoutVertex G'.edgeFinset z : Set (Sym2 W')) + ((t * d : ℕ) : ℕ∞)) +
          ((t * rigidityDeficit d : ℕ) : ℕ∞) := by rw [hdrop]
    _ = ((S.M {v : W' // v ≠ z}).eRk
            ((fillDelete G' z).edgeFinset : Set (Sym2 {v : W' // v ≠ z})) +
          ((t * rigidityDeficit d : ℕ) : ℕ∞)) + ((t * d : ℕ) : ℕ∞) := by
        rw [hfill, ← htrans_eq, add_right_comm]
    _ = ((t * d * Fintype.card {v : W' // v ≠ z} : ℕ) : ℕ∞) + ((t * d : ℕ) : ℕ∞) := by
        rw [hih_eq]
    _ = ((t * d * Fintype.card {v : W' // v ≠ z} + t * d : ℕ) : ℕ∞) :=
        (Nat.cast_add _ _).symm
    _ = ((t * d * Fintype.card W' : ℕ) : ℕ∞) := by
        congr 1
        calc t * d * Fintype.card {v : W' // v ≠ z} + t * d
            = t * d * (Fintype.card {v : W' // v ≠ z} + 1) := by ring
          _ = t * d * Fintype.card W' := by rw [hcard_sub]

theorem theorem16_full_rank {d t : ℕ} (hd : 3 ≤ d) (ht : 2 ≤ t)
    (S : MatroidUnionPackingSystem.{u} d t)
    (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hG : IsVertexKConnected G (10 * t * d * (d + 1))) :
    (S.M W).eRk (G.edgeFinset : Set (Sym2 W)) + ((t * rigidityDeficit d : ℕ) : ℕ∞) =
      ((t * d * Fintype.card W : ℕ) : ℕ∞) := by
  let k : ℕ := 10 * t * d * (d + 1)
  have h2td_le_k : 2 * t * d ≤ k := by
    calc 2 * t * d = (t * d) * 2 := by ring
      _ ≤ (t * d) * (10 * (d + 1)) := Nat.mul_le_mul_left (t * d) (by omega)
      _ = k := by dsimp only [k]; ring
  have hP : HasFullRank S W G :=
    packing_elimination_induction k (HasFullRank S)
      (fun W' _ hcard_eq => by
        classical
        exact ⟨inferInstance, inferInstance, S.complete_full_rank W' (by omega)⟩)
      (fun W' _ _ G' hGk _ => theorem16_lift hd ht S W' G' hGk)
      W G hG
  obtain ⟨eW, rG, hfr⟩ := hP
  exact isFullRank_congr S _ _ eW _ G rG _ hfr

end Thomassen
