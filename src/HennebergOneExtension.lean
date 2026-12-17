import RigidityBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.AffineSpace.Combination

namespace Thomassen

private lemma fintype_linearIndependent_iff {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] [AddCommGroup M] [Module R M] {v : ι → M} :
    LinearIndependent R v ↔ ∀ g : ι → R, ∑ i : ι, g i • v i = 0 → ∀ i : ι, g i = 0 := by
  rw [linearIndependent_iff']
  constructor
  · intro h g hg i
    exact h Finset.univ g hg i (Finset.mem_univ i)
  · intro h s g hg i hi
    have h' : ∑ j ∈ Finset.univ, (if j ∈ s then g j else 0) • v j = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · rw [← hg]
        exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
      · intro j _ hjs
        simp [hjs]
    simpa [hi] using h (fun j => if j ∈ s then g j else 0) h' i

private lemma update_at_self {α β : Type*} [DecidableEq α] (f : α → β) (a : α) (v : β) :
    Function.update f a v a = v := by
  simp

private lemma update_at_ne {α β : Type*} [DecidableEq α] (f : α → β) {a a' : α}
    (h : a' ≠ a) (v : β) : Function.update f a v a' = f a' := by
  simp [h]

private lemma sym2_mk_right_inj {V : Type*} (z : V) :
    Function.Injective (fun u : V => s(z, u)) := by
  intro u v h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, huv⟩ | ⟨hzv, huz⟩
  · exact huv
  · exact huz.trans hzv

private lemma sym2_map_injective {V W : Type*} (e : V ≃ W) :
    Function.Injective (Sym2.map e) := by
  intro x y h
  induction x using Sym2.ind with
  | _ u₁ v₁ =>
    induction y using Sym2.ind with
    | _ u₂ v₂ =>
      change s(e u₁, e v₁) = s(e u₂, e v₂) at h
      rw [Sym2.eq_iff] at h
      rw [Sym2.eq_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e.injective h1, e.injective h2⟩
      · exact Or.inr ⟨e.injective h1, e.injective h2⟩

lemma rigidityRow_mk {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (u v : V) (xi : V × Fin d) :
    rigidityRow p s(u, v) xi =
      (if xi.1 = u then p u xi.2 - p v xi.2 else 0) +
      (if xi.1 = v then p v xi.2 - p u xi.2 else 0) :=
  rfl

private lemma rigidityRow_eq_zero_of_notMem {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {e : Sym2 V} {xi : V × Fin d} (hxi : xi.1 ∉ e) :
    rigidityRow p e xi = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mem_iff, not_or] at hxi
    rw [rigidityRow_mk, if_neg hxi.1, if_neg hxi.2, add_zero]

lemma rigidityRow_update_of_notMem {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {z : V} {m : Fin d → ℝ} {e : Sym2 V} (hz : z ∉ e) (xi : V × Fin d) :
    rigidityRow (Function.update p z m) e xi = rigidityRow p e xi := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mem_iff, not_or] at hz
    simp only [rigidityRow_mk]
    rw [update_at_ne p (Ne.symm hz.1) m, update_at_ne p (Ne.symm hz.2) m]

lemma rigidityRow_pair_left {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {z u : V} (hzu : z ≠ u) (i : Fin d) :
    rigidityRow p s(z, u) (z, i) = p z i - p u i := by
  simp only [rigidityRow_mk, hzu, ↓reduceIte, add_zero]

theorem midpoint_linear_combination_zero {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {a b : V} (hab : a ≠ b) {N : Finset V}
    (haN : a ∉ N) (hbN : b ∉ N)
    (haff : AffineIndependent ℝ (fun v : (insert a (insert b N) : Finset V) => p v.1))
    {α_a α_b : ℝ} {β : N → ℝ}
    (h : α_a • ((1 / 2 : ℝ) • (p a + p b) - p a) +
         α_b • ((1 / 2 : ℝ) • (p a + p b) - p b) +
         ∑ u : N, β u • ((1 / 2 : ℝ) • (p a + p b) - p u.1) = 0) :
    α_a = α_b ∧ ∀ u : N, β u = 0 := by
  let S : Finset V := insert a (insert b N)
  let βsum : ℝ := ∑ u : N, β u
  let wV : V → ℝ := fun v =>
    if v = a then -(α_a - α_b) / 2 + (1 / 2 : ℝ) * βsum
    else if v = b then (α_a - α_b) / 2 + (1 / 2 : ℝ) * βsum
    else if hv : v ∈ N then -β ⟨v, hv⟩
    else 0
  let w : S → ℝ := fun v => wV v.1
  have ha_ins : a ∉ insert b N := by
    intro ha
    rcases Finset.mem_insert.mp ha with h' | h'
    · exact hab h'
    · exact haN h'
  have hwa : wV a = -(α_a - α_b) / 2 + (1 / 2 : ℝ) * βsum := by
    simp only [wV, ↓reduceIte]
  have hwb : wV b = (α_a - α_b) / 2 + (1 / 2 : ℝ) * βsum := by
    simp only [wV, hab.symm, ↓reduceIte]
  have hwu : ∀ u : N, wV u.1 = -β u := by
    intro u
    have hua : u.1 ≠ a := fun heq => haN (heq ▸ u.2)
    have hub : u.1 ≠ b := fun heq => hbN (heq ▸ u.2)
    simp only [wV, if_neg hua, if_neg hub, dif_pos u.2]
  have hw_sum : ∑ v : S, w v = 0 := by
    dsimp only [w]
    rw [Finset.sum_coe_sort S wV]
    dsimp only [S]
    rw [Finset.sum_insert ha_ins, Finset.sum_insert hbN, hwa, hwb]
    have hNsum : ∑ v ∈ N, wV v = -βsum := by
      rw [← Finset.sum_coe_sort N wV]
      exact (Finset.sum_congr rfl fun u _ => hwu u).trans (Finset.sum_neg_distrib _)
    rw [hNsum]
    ring
  have hw_vsub : (Finset.univ : Finset S).weightedVSub (fun v : S => p v.1) w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : Fin d → ℝ),
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero]
    dsimp only [w]
    rw [Finset.sum_coe_sort S (fun v => wV v • p v)]
    dsimp only [S]
    rw [Finset.sum_insert ha_ins, Finset.sum_insert hbN, hwa, hwb]
    have hNvec : ∑ v ∈ N, wV v • p v = ∑ u : N, (-β u) • p u.1 := by
      rw [← Finset.sum_coe_sort N (fun v => wV v • p v)]
      exact Finset.sum_congr rfl fun u _ => by rw [hwu u]
    rw [hNvec]
    funext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      Finset.sum_apply, smul_eq_mul] at hi ⊢
    have hsplit :
        ∑ u : N, β u * ((1 / 2 : ℝ) * (p a i + p b i) - p u.1 i) =
        βsum * ((1 / 2 : ℝ) * (p a i + p b i)) + ∑ u : N, (-β u) * p u.1 i := by
      dsimp only [βsum]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit] at hi
    rw [← hi]
    ring
  have hall : ∀ v : S, w v = 0 := fun v =>
    haff Finset.univ w hw_sum hw_vsub v (Finset.mem_univ v)
  have hβ0 : ∀ u : N, β u = 0 := by
    intro u
    have hu := hall ⟨u.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩
    change wV u.1 = 0 at hu
    rw [hwu u, neg_eq_zero] at hu
    exact hu
  refine ⟨?_, hβ0⟩
  have ha0 := hall ⟨a, Finset.mem_insert_self a _⟩
  change wV a = 0 at ha0
  have hβsum0 : βsum = 0 := Finset.sum_eq_zero fun u _ => hβ0 u
  rw [hwa, hβsum0] at ha0
  linarith

theorem rigidityRow_midpoint_add {V : Type*} [DecidableEq V] {d : ℕ}
    {p p' : V → Fin d → ℝ} {z a b : V} (hza : z ≠ a) (hzb : z ≠ b)
    (hpz : p' z = (1 / 2 : ℝ) • (p' a + p' b))
    (hp_ne : ∀ v, v ≠ z → p' v = p v)
    {xi : V × Fin d} (hxi : xi.1 ≠ z) :
    rigidityRow p' s(z, a) xi + rigidityRow p' s(z, b) xi =
      (1 / 2 : ℝ) * rigidityRow p s(a, b) xi := by
  have hpa : p' a = p a := hp_ne a hza.symm
  have hpb : p' b = p b := hp_ne b hzb.symm
  have hpzi : p' z xi.2 = (1 / 2 : ℝ) * (p a xi.2 + p b xi.2) := by
    rw [hpz, hpa, hpb, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  simp only [rigidityRow_mk, if_neg hxi, zero_add, hpa, hpb, hpzi]
  by_cases ha : xi.1 = a
  · by_cases hb : xi.1 = b
    · simp only [if_pos ha, if_pos hb]; ring
    · simp only [if_pos ha, if_neg hb]; ring
  · by_cases hb : xi.1 = b
    · simp only [if_neg ha, if_pos hb]; ring
    · simp only [if_neg ha, if_neg hb]; ring

theorem oneExtension_preserves_indep {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {F : Finset (Sym2 V)} {z a b : V} {N : Finset V}
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (haN : a ∉ N) (hbN : b ∉ N) (hzN : z ∉ N)
    (hzF : ∀ e ∈ F, z ∉ e) (heF : s(a, b) ∈ F)
    (hF : IsRigidityIndepAt p F)
    (haff : AffineIndependent ℝ (fun v : (insert a (insert b N) : Finset V) => p v.1)) :
    IsRigidityIndepAt (Function.update p z ((1 / 2 : ℝ) • (p a + p b)))
      ((F.erase s(a, b)) ∪ (insert a (insert b N)).image (fun u => s(z, u))) := by
  let m : Fin d → ℝ := (1 / 2 : ℝ) • (p a + p b)
  let p' : V → Fin d → ℝ := Function.update p z m
  let S : Finset V := insert a (insert b N)
  let star : Finset (Sym2 V) := S.image (fun u => s(z, u))
  let F0 : Finset (Sym2 V) := F.erase s(a, b)
  let F' : Finset (Sym2 V) := F0 ∪ star
  change LinearIndependent ℝ (fun e : F' => rigidityRow p' e.1)
  rw [fintype_linearIndependent_iff]
  intro c hc
  let cV : Sym2 V → ℝ := fun e => if he : e ∈ F' then c ⟨e, he⟩ else 0
  have ha_ins : a ∉ insert b N := by
    intro ha
    rcases Finset.mem_insert.mp ha with h' | h'
    · exact hab h'
    · exact haN h'
  have hdisj : Disjoint F0 star := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨u, _, rfl⟩
    exact hzF s(z, u) (Finset.mem_of_mem_erase he1) (Sym2.mem_iff.mpr (Or.inl rfl))
  have hc_expand : ∀ xi : V × Fin d,
      (∑ e ∈ F0, cV e * rigidityRow p' e xi) +
      cV s(z, a) * rigidityRow p' s(z, a) xi +
      cV s(z, b) * rigidityRow p' s(z, b) xi +
      (∑ u : N, cV s(z, u.1) * rigidityRow p' s(z, u.1) xi) = 0 := by
    intro xi
    have hxi : ∑ e ∈ F', cV e * rigidityRow p' e xi = 0 := by
      have h1 := congrFun hc xi
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1
      rw [← h1, ← Finset.sum_coe_sort F' (fun e => cV e * rigidityRow p' e xi)]
      exact Finset.sum_congr rfl fun e _ => by simp only [cV, dif_pos e.2]
    have hstar : ∑ e ∈ star, cV e * rigidityRow p' e xi =
        cV s(z, a) * rigidityRow p' s(z, a) xi +
        (cV s(z, b) * rigidityRow p' s(z, b) xi +
         ∑ u : N, cV s(z, u.1) * rigidityRow p' s(z, u.1) xi) := by
      dsimp only [star]
      rw [Finset.sum_image (fun u _ v _ h => sym2_mk_right_inj z h)]
      dsimp only [S]
      rw [Finset.sum_insert ha_ins, Finset.sum_insert hbN,
        Finset.sum_coe_sort N (fun u => cV s(z, u) * rigidityRow p' s(z, u) xi)]
    rw [show F' = F0 ∪ star from rfl, Finset.sum_union hdisj, hstar] at hxi
    linarith
  have hpz : p' z = m := update_at_self p z m
  have hp_ne : ∀ v, v ≠ z → p' v = p v := fun v hv => update_at_ne p hv m
  have hmid_eq :
      cV s(z, a) • (m - p a) + cV s(z, b) • (m - p b) +
      ∑ u : N, cV s(z, u.1) • (m - p u.1) = 0 := by
    funext i
    have hz_eq := hc_expand (z, i)
    have hF0_zero : ∑ e ∈ F0, cV e * rigidityRow p' e (z, i) = 0 :=
      Finset.sum_eq_zero fun e he => by
        rw [rigidityRow_eq_zero_of_notMem (hzF e (Finset.mem_of_mem_erase he)), mul_zero]
    have hza_row : rigidityRow p' s(z, a) (z, i) = m i - p a i := by
      rw [rigidityRow_pair_left hza, hpz, hp_ne a hza.symm]
    have hzb_row : rigidityRow p' s(z, b) (z, i) = m i - p b i := by
      rw [rigidityRow_pair_left hzb, hpz, hp_ne b hzb.symm]
    have hzu_row : ∀ u : N, rigidityRow p' s(z, u.1) (z, i) = m i - p u.1 i := by
      intro u
      have hzu : z ≠ u.1 := fun heq => hzN (heq.symm ▸ u.2)
      rw [rigidityRow_pair_left hzu, hpz, hp_ne u.1 hzu.symm]
    simp only [hF0_zero, zero_add, hza_row, hzb_row] at hz_eq
    simp_rw [hzu_row] at hz_eq
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      Finset.sum_apply, smul_eq_mul] using hz_eq
  obtain ⟨hcab, hcN⟩ :=
    midpoint_linear_combination_zero hab haN hbN haff (β := fun u : N => cV s(z, u.1)) hmid_eq
  let gV : Sym2 V → ℝ := fun e => if e = s(a, b) then (1 / 2 : ℝ) * cV s(z, a) else cV e
  have hg_sum : ∑ e : F, gV e.1 • rigidityRow p e.1 = 0 := by
    funext xi
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [Finset.sum_coe_sort F (fun e => gV e * rigidityRow p e xi),
      ← Finset.add_sum_erase F (fun e => gV e * rigidityRow p e xi) heF]
    have hgab : gV s(a, b) = (1 / 2 : ℝ) * cV s(z, a) := by simp only [gV, if_pos rfl]
    have hg0 : ∑ e ∈ F.erase s(a, b), gV e * rigidityRow p e xi =
        ∑ e ∈ F0, cV e * rigidityRow p e xi :=
      Finset.sum_congr rfl fun e he => by
        simp only [gV, if_neg (Finset.ne_of_mem_erase he)]
    rw [hgab, hg0]
    by_cases hxi : xi.1 = z
    · have hz_eq : ∀ e ∈ F, rigidityRow p e xi = 0 := fun e he => by
        apply rigidityRow_eq_zero_of_notMem
        rw [hxi]
        exact hzF e he
      rw [hz_eq s(a, b) heF, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun e he => by
        rw [hz_eq e (Finset.mem_of_mem_erase he), mul_zero]
    · have hmid :
          rigidityRow p' s(z, a) xi + rigidityRow p' s(z, b) xi =
            (1 / 2 : ℝ) * rigidityRow p s(a, b) xi :=
        rigidityRow_midpoint_add hza hzb
          (by rw [hpz, hp_ne a hza.symm, hp_ne b hzb.symm]) hp_ne hxi
      have hF0_eq : ∑ e ∈ F0, cV e * rigidityRow p e xi =
          ∑ e ∈ F0, cV e * rigidityRow p' e xi :=
        Finset.sum_congr rfl fun e he => by
          dsimp only [p']
          rw [rigidityRow_update_of_notMem (hzF e (Finset.mem_of_mem_erase he))]
      have hN_zero : ∑ u : N, cV s(z, u.1) * rigidityRow p' s(z, u.1) xi = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [hcN u, zero_mul]
      have htot := hc_expand xi
      rw [hN_zero, add_zero, ← hcab] at htot
      have hterm : (1 / 2 : ℝ) * cV s(z, a) * rigidityRow p s(a, b) xi =
          cV s(z, a) * rigidityRow p' s(z, a) xi + cV s(z, a) * rigidityRow p' s(z, b) xi := by
        calc (1 / 2 : ℝ) * cV s(z, a) * rigidityRow p s(a, b) xi
            = cV s(z, a) * ((1 / 2 : ℝ) * rigidityRow p s(a, b) xi) := by ring
          _ = cV s(z, a) * (rigidityRow p' s(z, a) xi + rigidityRow p' s(z, b) xi) := by rw [hmid]
          _ = _ := by ring
      rw [hF0_eq, hterm]
      linarith
  have hg_zero : ∀ e : F, gV e.1 = 0 :=
    fintype_linearIndependent_iff.mp hF (fun e : F => gV e.1) hg_sum
  have hca0 : cV s(z, a) = 0 := by
    have h1 := hg_zero ⟨s(a, b), heF⟩
    simp only [gV, if_pos rfl] at h1
    linarith
  have hcb0 : cV s(z, b) = 0 := hcab.symm.trans hca0
  intro e
  have he_eq : c e = cV e.1 := by simp only [cV, dif_pos e.2]
  rw [he_eq]
  rcases Finset.mem_union.mp e.2 with h1 | h2
  · have h3 := hg_zero ⟨e.1, Finset.mem_of_mem_erase h1⟩
    simp only [gV, if_neg (Finset.ne_of_mem_erase h1)] at h3
    exact h3
  · rcases Finset.mem_image.mp h2 with ⟨u, hu, heu⟩
    rw [← heu]
    rcases Finset.mem_insert.mp hu with hua | hu'
    · rw [hua]; exact hca0
    · rcases Finset.mem_insert.mp hu' with hub | hu''
      · rw [hub]; exact hcb0
      · exact hcN ⟨u, hu''⟩

theorem card_oneExtension {V : Type*} [DecidableEq V]
    {F : Finset (Sym2 V)} {z a b : V} {N : Finset V}
    (hab : a ≠ b) (haN : a ∉ N) (hbN : b ∉ N)
    (hzF : ∀ e ∈ F, z ∉ e) (heF : s(a, b) ∈ F) :
    ((F.erase s(a, b)) ∪ (insert a (insert b N)).image (fun u => s(z, u))).card =
      F.card + N.card + 1 := by
  let S : Finset V := insert a (insert b N)
  have hdisj : Disjoint (F.erase s(a, b)) (S.image (fun u => s(z, u))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨u, _, rfl⟩
    exact hzF s(z, u) (Finset.mem_of_mem_erase he1) (Sym2.mem_iff.mpr (Or.inl rfl))
  have ha_ins : a ∉ insert b N := by
    intro ha
    rcases Finset.mem_insert.mp ha with h | h
    · exact hab h
    · exact haN h
  have hS : S.card = N.card + 2 := by
    dsimp only [S]
    rw [Finset.card_insert_eq_ite, if_neg ha_ins, Finset.card_insert_eq_ite, if_neg hbN]
  have himg : (S.image (fun u => s(z, u))).card = S.card :=
    Finset.card_image_of_injective S (sym2_mk_right_inj z)
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨s(a, b), heF⟩
  have herase : (F.erase s(a, b)).card = F.card - 1 := Finset.card_erase_of_mem heF
  rw [Finset.card_union_of_disjoint hdisj, himg, hS, herase]
  omega

theorem card_oneExtension_of_card_eq {V : Type*} [DecidableEq V] {d : ℕ}
    {F : Finset (Sym2 V)} {z a b : V} {N : Finset V}
    (hd : 1 ≤ d) (hN : N.card = d - 1)
    (hab : a ≠ b) (haN : a ∉ N) (hbN : b ∉ N)
    (hzF : ∀ e ∈ F, z ∉ e) (heF : s(a, b) ∈ F) :
    ((F.erase s(a, b)) ∪ (insert a (insert b N)).image (fun u => s(z, u))).card =
      F.card + d := by
  rw [card_oneExtension hab haN hbN hzF heF, hN]
  omega

theorem oneExtension_subset_of_neighbors {V : Type*} [DecidableEq V]
    {F G_minus_z G_edges : Finset (Sym2 V)} {z a b : V} {N neighbors : Finset V}
    (hFG : F ⊆ G_minus_z) (hsub : G_minus_z ⊆ G_edges)
    (hNsub : insert a (insert b N) ⊆ neighbors)
    (hinc : ∀ u ∈ neighbors, s(z, u) ∈ G_edges) :
    (F.erase s(a, b)) ∪ (insert a (insert b N)).image (fun u => s(z, u)) ⊆ G_edges := by
  intro e he
  rcases Finset.mem_union.mp he with h1 | h2
  · exact hsub (hFG (Finset.mem_of_mem_erase h1))
  · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
    exact hinc u (hNsub hu)

theorem oneExtension_preserves_genericIndep_of_card_le {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {F : Finset (Sym2 V)} {z a b : V} {N : Finset V}
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (haN : a ∉ N) (hbN : b ∉ N) (hzN : z ∉ N)
    (hzF : ∀ e ∈ F, z ∉ e) (heF : s(a, b) ∈ F)
    (hF : IsRigidityIndepAt p F)
    (hgp : InGeneralPosition p)
    (hcard : (insert a (insert b N)).card ≤ d + 1) :
    IsGenericRigidityIndep d
      ((F.erase s(a, b)) ∪ (insert a (insert b N)).image (fun u => s(z, u))) :=
  ⟨Function.update p z ((1 / 2 : ℝ) • (p a + p b)),
    oneExtension_preserves_indep hab hza hzb haN hbN hzN hzF heF hF (hgp _ hcard)⟩

theorem oneExtension_preserves_genericIndep_of_generalPosition {V : Type*} [DecidableEq V] {d : ℕ}
    {p : V → Fin d → ℝ} {F : Finset (Sym2 V)} {z a b : V} {N : Finset V}
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (haN : a ∉ N) (hbN : b ∉ N) (hzN : z ∉ N)
    (hzF : ∀ e ∈ F, z ∉ e) (heF : s(a, b) ∈ F)
    (hF : IsRigidityIndepAt p F)
    (hgp : InGeneralPosition p)
    (hcard : N.card ≤ d - 1) :
    IsGenericRigidityIndep d
      ((F.erase s(a, b)) ∪ (insert a (insert b N)).image (fun u => s(z, u))) := by
  cases d with
  | zero =>
    exfalso
    have h0 : ∑ e : F, (if e.1 = s(a, b) then (1 : ℝ) else 0) • rigidityRow p e.1 = 0 := by
      funext ⟨_, i⟩
      exact i.elim0
    have h1 := fintype_linearIndependent_iff.mp hF
      (fun e : F => if e.1 = s(a, b) then (1 : ℝ) else 0) h0 ⟨s(a, b), heF⟩
    simp only [if_pos rfl] at h1
    exact one_ne_zero h1
  | succ d' =>
    refine oneExtension_preserves_genericIndep_of_card_le
      hab hza hzb haN hbN hzN hzF heF hF hgp ?_
    have hle : (insert a (insert b N)).card ≤ N.card + 2 :=
      (Finset.card_insert_le a _).trans (Nat.add_le_add_right (Finset.card_insert_le b N) 1)
    omega

private lemma exists_subset_card {V : Type*} [DecidableEq V] :
    ∀ (s : Finset V) (n : ℕ), n ≤ s.card → ∃ t ⊆ s, t.card = n := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    exact ⟨∅, Finset.Subset.rfl, by rw [Finset.card_empty] at hn ⊢; omega⟩
  | @insert x s hx ih =>
    intro n hn
    rw [Finset.card_insert_eq_ite, if_neg hx] at hn
    cases n with
    | zero => exact ⟨∅, Finset.empty_subset _, Finset.card_empty⟩
    | succ m =>
      obtain ⟨t, hts, htc⟩ := ih m (by omega)
      have hxt : x ∉ t := fun h => hx (hts h)
      refine ⟨insert x t, Finset.insert_subset_insert x hts, ?_⟩
      rw [Finset.card_insert_eq_ite, if_neg hxt, htc]

private lemma exists_pairwise_disjoint_subsets {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (sizes : Fin k → ℕ) (M : Finset V),
      (∑ j : Fin k, sizes j) ≤ M.card →
      ∃ parts : Fin k → Finset V,
        (∀ j, parts j ⊆ M) ∧
        Pairwise (Function.onFun Disjoint parts) ∧
        (∀ j, (parts j).card = sizes j)
  | 0, _, _, _ =>
    ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, sizes, M, hle => by
    rw [Fin.sum_univ_succ] at hle
    obtain ⟨A, hAM, hAc⟩ := exists_subset_card M (sizes 0) (by omega)
    have hcard_split : (M \ A).card + A.card = M.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp hx).2)]
      congr 1
      apply Finset.ext
      intro x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases hx : x ∈ A
      · simp [hx, hAM hx]
      · simp [hx]
    obtain ⟨rest, hrest_sub, hrest_disj, hrest_card⟩ :=
      exists_pairwise_disjoint_subsets (fun j : Fin k => sizes j.succ) (M \ A) (by omega)
    refine ⟨Fin.cases A rest, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hAM
      | succ j' => exact (hrest_sub j').trans Finset.sdiff_subset
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          change Disjoint A (rest j')
          rw [Finset.disjoint_left]
          intro x hxA hxr
          exact (Finset.mem_sdiff.mp (hrest_sub j' hxr)).2 hxA
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          change Disjoint (rest i') A
          rw [Finset.disjoint_left]
          intro x hxr hxA
          exact (Finset.mem_sdiff.mp (hrest_sub i' hxr)).2 hxA
        | succ j' =>
          change Disjoint (rest i') (rest j')
          exact hrest_disj (fun h => hij (congrArg Fin.succ h))
    · intro j
      cases j using Fin.cases with
      | zero => exact hAc
      | succ j' => exact hrest_card j'

theorem partition_neighbors_for_split {V : Type*} [DecidableEq V]
    {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) {M : Finset V}
    (hM : t * d - 1 ≤ M.card) (j₀ : Fin t) :
    ∃ parts : Fin t → Finset V,
      (∀ j, parts j ⊆ M) ∧
      Pairwise (Function.onFun Disjoint parts) ∧
      (parts j₀).card = d - 1 ∧
      (∀ j, j ≠ j₀ → (parts j).card = d) := by
  let sizes : Fin t → ℕ := fun j => if j = j₀ then d - 1 else d
  have hsum : ∑ j : Fin t, sizes j = t * d - 1 := by
    rw [← Finset.add_sum_erase Finset.univ sizes (Finset.mem_univ j₀)]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, sizes j = (t - 1) * d := by
      have heq : ∑ j ∈ Finset.univ.erase j₀, sizes j =
          ∑ _j ∈ Finset.univ.erase j₀, d :=
        Finset.sum_congr rfl fun j hj => by
          simp only [sizes, if_neg (Finset.ne_of_mem_erase hj)]
      rw [heq, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have hj0 : sizes j₀ = d - 1 := by simp only [sizes, if_pos rfl]
    have htd : (t - 1) * d + d = t * d := by
      cases t with
      | zero => omega
      | succ t' => simp [Nat.add_mul, Nat.one_mul]
    rw [hrest, hj0]
    omega
  obtain ⟨parts, hsub, hdisj, hcard⟩ :=
    exists_pairwise_disjoint_subsets sizes M (by omega)
  refine ⟨parts, hsub, hdisj, ?_, ?_⟩
  · simpa only [sizes, if_pos rfl] using hcard j₀
  · intro j hj
    simpa only [sizes, if_neg hj] using hcard j

theorem partition_neighbors_with_edge {V : Type*} [DecidableEq V]
    {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) {degSet : Finset V}
    (hdeg : t * d + 1 ≤ degSet.card) {a b : V}
    (ha : a ∈ degSet) (hb : b ∈ degSet) (hab : a ≠ b) (j₀ : Fin t) :
    ∃ parts : Fin t → Finset V,
      (∀ j, parts j ⊆ degSet) ∧
      Pairwise (Function.onFun Disjoint parts) ∧
      (∀ j, a ∉ parts j) ∧
      (∀ j, b ∉ parts j) ∧
      (parts j₀).card = d - 1 ∧
      (∀ j, j ≠ j₀ → (parts j).card = d) := by
  let M : Finset V := (degSet.erase a).erase b
  have hba : b ∈ degSet.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hMcard : M.card = degSet.card - 2 := by
    dsimp only [M]
    rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha]
    omega
  obtain ⟨parts, hsub, hdisj, hj₀, hrest⟩ :=
    partition_neighbors_for_split ht hd (M := M) (by omega) j₀
  refine ⟨parts, ?_, hdisj, ?_, ?_, hj₀, hrest⟩
  · intro j x hx
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hsub j hx))
  · intro j hxa
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hsub j hxa))).1 rfl
  · intro j hxb
    exact (Finset.mem_erase.mp (hsub j hxb)).1 rfl

lemma rigidityRow_comp_equiv_symm {V W : Type*} [DecidableEq V] [DecidableEq W] {d : ℕ}
    (e : V ≃ W) (p : V → Fin d → ℝ) (f : Sym2 V) (xi : V × Fin d) :
    rigidityRow (fun w => p (e.symm w)) (Sym2.map e f) (e xi.1, xi.2) =
      rigidityRow p f xi := by
  induction f using Sym2.ind with
  | _ u v =>
    change rigidityRow (fun w => p (e.symm w)) s(e u, e v) (e xi.1, xi.2) = rigidityRow p s(u, v) xi
    simp only [rigidityRow_mk, e.apply_eq_iff_eq, e.symm_apply_apply]

theorem isRigidityIndepAt_map_equiv {V W : Type*} [DecidableEq V] [DecidableEq W] {d : ℕ}
    (e : V ≃ W) {p : V → Fin d → ℝ} {F : Finset (Sym2 V)}
    (hF : IsRigidityIndepAt p F) :
    IsRigidityIndepAt (fun w => p (e.symm w)) (F.image (Sym2.map e)) := by
  change LinearIndependent ℝ
    (fun f : F.image (Sym2.map e) => rigidityRow (fun w => p (e.symm w)) f.1)
  rw [fintype_linearIndependent_iff]
  intro c hc
  let cW : Sym2 W → ℝ := fun f => if hf : f ∈ F.image (Sym2.map e) then c ⟨f, hf⟩ else 0
  have hg : ∑ f : F, cW (Sym2.map e f.1) • rigidityRow p f.1 = 0 := by
    funext xi
    have h1 := congrFun hc (e xi.1, xi.2)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 ⊢
    have h2 : ∑ f ∈ F.image (Sym2.map e),
        cW f * rigidityRow (fun w => p (e.symm w)) f (e xi.1, xi.2) = 0 := by
      rw [← h1, ← Finset.sum_coe_sort (F.image (Sym2.map e))
        (fun f => cW f * rigidityRow (fun w => p (e.symm w)) f (e xi.1, xi.2))]
      exact Finset.sum_congr rfl fun f _ => by simp only [cW, dif_pos f.2]
    rw [Finset.sum_image (fun x _ y _ h => sym2_map_injective e h)] at h2
    rw [← h2, Finset.sum_coe_sort F (fun f => cW (Sym2.map e f) * rigidityRow p f xi)]
    exact Finset.sum_congr rfl fun f _ => by rw [rigidityRow_comp_equiv_symm]
  have hzero := fintype_linearIndependent_iff.mp hF (fun f : F => cW (Sym2.map e f.1)) hg
  intro f
  rcases Finset.mem_image.mp f.2 with ⟨g, hgF, hgf⟩
  have h0 := hzero ⟨g, hgF⟩
  simp only [cW, hgf, dif_pos f.2] at h0
  exact h0

theorem isGenericRigidityIndep_map_equiv {V W : Type*} [DecidableEq V] [DecidableEq W] {d : ℕ}
    (e : V ≃ W) {F : Finset (Sym2 V)}
    (hF : IsGenericRigidityIndep d F) :
    IsGenericRigidityIndep d (F.image (Sym2.map e)) := by
  obtain ⟨p, hp⟩ := hF
  exact ⟨fun w => p (e.symm w), isRigidityIndepAt_map_equiv e hp⟩

end Thomassen
