import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import RankCounting
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp

namespace Thomassen

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

/-- The order on a subset induced by the positions in a permutation. -/
def permOrderRel (π : Equiv.Perm α) (S : Finset α) (a b : {x // x ∈ S}) : Prop :=
  π.symm a.1 ≤ π.symm b.1

theorem permOrderRel_isTrans (π : Equiv.Perm α) (S : Finset α) :
    IsTrans {x // x ∈ S} (permOrderRel π S) := by
  refine ⟨?_⟩
  intro a b c hab hbc
  exact le_trans hab hbc

theorem permOrderRel_antisymm (π : Equiv.Perm α) (S : Finset α) :
    Std.Antisymm (permOrderRel π S) := by
  refine ⟨?_⟩
  intro a b hab hba
  apply Subtype.ext
  exact π.symm.injective (le_antisymm hab hba)

theorem permOrderRel_total (π : Equiv.Perm α) (S : Finset α) :
    Std.Total (permOrderRel π S) := by
  refine ⟨?_⟩
  intro a b
  exact le_total _ _

/-- The list of elements of `S`, in the order in which they occur in `π`. -/
noncomputable def inducedOrderList (π : Equiv.Perm α) (S : Finset α) :
    List {x // x ∈ S} := by
  classical
  let r := permOrderRel π S
  letI : DecidableRel r := Classical.decRel r
  letI : IsTrans {x // x ∈ S} r := permOrderRel_isTrans π S
  letI : Std.Antisymm r := permOrderRel_antisymm π S
  letI : Std.Total r := permOrderRel_total π S
  exact (Finset.univ : Finset {x // x ∈ S}).sort r

@[simp]
theorem inducedOrderList_nodup (π : Equiv.Perm α) (S : Finset α) :
    (inducedOrderList π S).Nodup := by
  classical
  unfold inducedOrderList
  let r := permOrderRel π S
  letI : DecidableRel r := Classical.decRel r
  letI : IsTrans {x // x ∈ S} r := permOrderRel_isTrans π S
  letI : Std.Antisymm r := permOrderRel_antisymm π S
  letI : Std.Total r := permOrderRel_total π S
  exact Finset.sort_nodup Finset.univ r

@[simp]
theorem inducedOrderList_length (π : Equiv.Perm α) (S : Finset α) :
    (inducedOrderList π S).length = S.card := by
  classical
  unfold inducedOrderList
  let r := permOrderRel π S
  letI : DecidableRel r := Classical.decRel r
  letI : IsTrans {x // x ∈ S} r := permOrderRel_isTrans π S
  letI : Std.Antisymm r := permOrderRel_antisymm π S
  letI : Std.Total r := permOrderRel_total π S
  simp

/-- Relabelling all elements of a subset by a permutation relabels its induced order. -/
theorem inducedOrderList_relabel (π τ : Equiv.Perm α) (S : Finset α)
    (hτ : ∀ x, x ∈ S ↔ τ x ∈ S) :
    inducedOrderList (π.trans τ) S =
      (inducedOrderList π S).map (τ.subtypePerm (fun x => (hτ x).symm)) := by
  classical
  let f : Equiv.Perm {x // x ∈ S} := τ.subtypePerm (fun x => (hτ x).symm)
  let r := permOrderRel π S
  let r' := permOrderRel (π.trans τ) S
  letI : DecidableRel r := Classical.decRel r
  letI : IsTrans {x // x ∈ S} r := permOrderRel_isTrans π S
  letI : Std.Antisymm r := permOrderRel_antisymm π S
  letI : Std.Total r := permOrderRel_total π S
  letI : DecidableRel r' := Classical.decRel r'
  letI : IsTrans {x // x ∈ S} r' := permOrderRel_isTrans (π.trans τ) S
  letI : Std.Antisymm r' := permOrderRel_antisymm (π.trans τ) S
  letI : Std.Total r' := permOrderRel_total (π.trans τ) S
  have hrel : ∀ a ∈ (Finset.univ : Finset {x // x ∈ S}),
      ∀ b ∈ (Finset.univ : Finset {x // x ∈ S}),
        r a b ↔ r' (f a) (f b) := by
    intro a ha b hb
    change π.symm a.1 ≤ π.symm b.1 ↔ (π.trans τ).symm (f a).1 ≤ (π.trans τ).symm (f b).1
    simp [f, Equiv.symm_trans_apply]
  have hmap : (Finset.univ : Finset {x // x ∈ S}).map f.toEmbedding = Finset.univ :=
    Finset.map_univ_equiv f
  unfold inducedOrderList
  calc
    (Finset.univ : Finset {x // x ∈ S}).sort r' =
        ((Finset.univ : Finset {x // x ∈ S}).map f.toEmbedding).sort r' := by rw [hmap]
    _ = ((Finset.univ : Finset {x // x ∈ S}).sort r).map f.toEmbedding :=
      (Finset.map_sort f.toEmbedding Finset.univ r r' hrel).symm


/-- `idxOf` commutes with an injective relabelling of a nodup list. -/
theorem idxOf_map_of_injective {β γ : Type*} [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ]
    (f : β → γ) (hf : Function.Injective f) (l : List β) (hl : l.Nodup)
    (x : β) (hx : x ∈ l) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  have hi : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  have hget : l.get ⟨l.idxOf x, hi⟩ = x := List.idxOf_get hi
  have hlen : (l.map f).length = l.length := by simp
  have hidx := List.get_idxOf (hl.map hf)
    (⟨l.idxOf x, by simpa [hlen] using hi⟩ : Fin (l.map f).length)
  simpa [List.getElem_map, hget] using hidx

/-- The number of elements of `S` preceding `x` in the ordering induced by `π`. -/
noncomputable def inducedRank (π : Equiv.Perm α) (S : Finset α) (x : {x // x ∈ S}) : ℕ :=
  (inducedOrderList π S).idxOf x

theorem inducedOrderList_mem (π : Equiv.Perm α) (S : Finset α) (x : {x // x ∈ S}) :
    x ∈ inducedOrderList π S := by
  classical
  unfold inducedOrderList
  let r := permOrderRel π S
  letI : DecidableRel r := Classical.decRel r
  letI : IsTrans {x // x ∈ S} r := permOrderRel_isTrans π S
  letI : Std.Antisymm r := permOrderRel_antisymm π S
  letI : Std.Total r := permOrderRel_total π S
  exact (Finset.mem_sort r).2 (Finset.mem_univ x)

theorem inducedRank_relabel (π τ : Equiv.Perm α) (S : Finset α)
    (hτ : ∀ z, z ∈ S ↔ τ z ∈ S) (x : {x // x ∈ S}) :
    inducedRank (π.trans τ) S (τ.subtypePerm (fun z => (hτ z).symm) x) =
      inducedRank π S x := by
  classical
  classical
  unfold inducedRank
  rw [inducedOrderList_relabel π τ S hτ]
  let f : Equiv.Perm {z // z ∈ S} := τ.subtypePerm (fun z => (hτ z).symm)
  exact idxOf_map_of_injective (f := f) (Equiv.injective f) _
    (inducedOrderList_nodup π S) x (inducedOrderList_mem π S x)

/-- A fixed relative position occurs equally often for any two distinguished elements of `S`. -/
theorem inducedRank_fiber_card_eq [Fintype (Equiv.Perm α)] (S : Finset α) (x y : {x // x ∈ S}) (k : ℕ) :
    (Finset.univ.filter (fun π : Equiv.Perm α => inducedRank π S x = k)).card =
      (Finset.univ.filter (fun π : Equiv.Perm α => inducedRank π S y = k)).card := by
  classical
  let τ : Equiv.Perm α := Equiv.swap x.1 y.1
  have hτ : ∀ z, z ∈ S ↔ τ z ∈ S := by
    intro z
    by_cases hzx : z = x.1
    · subst z
      simp [τ, x.2, y.2]
    · by_cases hzy : z = y.1
      · subst z
        simp [τ, x.2, y.2]
      · simp [τ, Equiv.swap_apply_def, hzx, hzy]
  let f : Equiv.Perm {z // z ∈ S} := τ.subtypePerm (fun z => (hτ z).symm)
  have hfx : f x = y := by
    apply Subtype.ext
    simp [f, τ, Equiv.Perm.subtypePerm_apply, Equiv.swap_apply_left]
  have hττ : τ.trans τ = Equiv.refl α := by
    apply Equiv.ext
    intro z
    simp [τ, Equiv.swap_apply_def]
  apply Finset.card_bij (fun π _ => π.trans τ)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    have hr := inducedRank_relabel π τ S hτ x
    rw [hfx] at hr
    rw [hr]
    exact hπ
  · intro a ha b hb hab
    apply Equiv.ext
    intro z
    have hz := congrArg (fun e : Equiv.Perm α => e z) hab
    apply τ.injective
    simpa [Equiv.trans_apply] using hz
  · intro b hb
    refine ⟨b.trans τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hr := inducedRank_relabel b τ S hτ y
      have hfy : f y = x := by
        apply Subtype.ext
        simp [f, τ, Equiv.Perm.subtypePerm_apply, Equiv.swap_apply_right]
      rw [hfy] at hr
      rw [hr]
      exact hb
    · simp [Equiv.trans_assoc, hττ]


/-- The cardinality of the set of global orderings inducing a given relative rank. -/
noncomputable def inducedRankFiberCard [Fintype (Equiv.Perm α)] (S : Finset α)
    (x : {x // x ∈ S}) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm α => inducedRank π S x = k)).card

/-- For each fixed global ordering and each valid position, exactly one element of `S`
occupies that position in the induced order. -/
theorem inducedRank_position_singleton (π : Equiv.Perm α) (S : Finset α)
    (k : ℕ) (hk : k < S.card) :
    Fintype.card {x : {x // x ∈ S} // inducedRank π S x = k} = 1 := by
  classical
  let l := inducedOrderList π S
  have hlen : l.length = S.card := inducedOrderList_length π S
  let i : Fin l.length := ⟨k, by simpa [hlen] using hk⟩
  let y : {x // x ∈ S} := l.get i
  have hy : inducedRank π S y = k := by
    change l.idxOf (l.get i) = k
    have hidx : l.idxOf (l.get i) = i.val :=
      List.get_idxOf (inducedOrderList_nodup π S) i
    simpa only [i] using hidx
  have huniq : ∀ z : {x // x ∈ S}, inducedRank π S z = k → z = y := by
    intro z hz
    have hz' : l.idxOf z = k := by
      simpa [inducedRank, l] using hz
    have hlt : l.idxOf z < l.length := by
      rw [hz', hlen]
      exact hk
    have hget := List.idxOf_get hlt
    have hi : i = ⟨l.idxOf z, hlt⟩ := by
      apply Fin.ext
      exact hz'.symm
    have hyz : y = z := by
      dsimp [y]
      rw [hi]
      exact hget
    exact hyz.symm
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨y, hy⟩, ?_⟩
  intro z
  apply Subtype.ext
  exact huniq z.val z.property

/-- Double counting the pair (distinguished vertex, global ordering) shows that each
relative rank has the same number of global orderings. -/
theorem inducedRank_fiber_card_mul [Fintype (Equiv.Perm α)]
    (S : Finset α) (x₀ : {x // x ∈ S}) (k : ℕ) (hk : k < S.card) :
    S.card * inducedRankFiberCard S x₀ k = Fintype.card (Equiv.Perm α) := by
  classical
  let A : {x // x ∈ S} → Type _ := fun x => {π : Equiv.Perm α // inducedRank π S x = k}
  let B : Equiv.Perm α → Type _ := fun π => {x : {x // x ∈ S} // inducedRank π S x = k}
  let e : (Σ x, A x) ≃ (Σ π, B π) := {
    toFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
    invFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  have hcard := Fintype.card_congr e
  have hleft : Fintype.card (Σ x, A x) =
      S.card * inducedRankFiberCard S x₀ k := by
    rw [Fintype.card_sigma]
    have hAx : ∀ x : {x // x ∈ S}, Fintype.card (A x) = inducedRankFiberCard S x k := by
      intro x
      simp [A, inducedRankFiberCard, Fintype.card_subtype]
    simp_rw [hAx]
    have hconst : ∀ x : {x // x ∈ S}, inducedRankFiberCard S x k =
        inducedRankFiberCard S x₀ k := by
      intro x
      simpa [inducedRankFiberCard] using inducedRank_fiber_card_eq S x x₀ k
    simp_rw [hconst]
    change (∑ x ∈ (Finset.univ : Finset {x // x ∈ S}),
      inducedRankFiberCard S x₀ k) = S.card * inducedRankFiberCard S x₀ k
    rw [Finset.sum_const]
    simp [Fintype.card_coe, Nat.nsmul_eq_mul]
  have hright : Fintype.card (Σ π, B π) = Fintype.card (Equiv.Perm α) := by
    rw [Fintype.card_sigma]
    change (∑ π : Equiv.Perm α,
      Fintype.card {x : {x // x ∈ S} // inducedRank π S x = k}) = _
    calc
      (∑ π : Equiv.Perm α,
        Fintype.card {x : {x // x ∈ S} // inducedRank π S x = k}) =
          ∑ π : Equiv.Perm α, 1 := by
            apply Finset.sum_congr rfl
            intro π hπ
            exact inducedRank_position_singleton π S k hk
      _ = Fintype.card (Equiv.Perm α) := by simp
  calc
    S.card * inducedRankFiberCard S x₀ k = Fintype.card (Σ x, A x) := hleft.symm
    _ = Fintype.card (Σ π, B π) := hcard
    _ = Fintype.card (Equiv.Perm α) := hright

/-- The restriction of a uniformly random ordering of the ambient finite set to `S`
is uniform: the relative rank of any fixed `x ∈ S` is uniform on `Fin S.card`. -/
theorem inducedRank_fiber_card_uniform [Fintype (Equiv.Perm α)]
    (S : Finset α) (hS : S.Nonempty) (x : {x // x ∈ S})
    (k l : ℕ) (hk : k < S.card) (hl : l < S.card) :
    inducedRankFiberCard S x k = inducedRankFiberCard S x l := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hk' := inducedRank_fiber_card_mul S x k hk
  have hl' := inducedRank_fiber_card_mul S x l hl
  apply Nat.mul_left_cancel hpos
  exact hk'.trans hl'.symm


/-- The relative position, packaged as an element of `Fin S.card`. -/
noncomputable def inducedRankFin (π : Equiv.Perm α) (S : Finset α)
    (x : {x // x ∈ S}) : Fin S.card :=
  ⟨inducedRank π S x, by
    unfold inducedRank
    rw [← inducedOrderList_length π S]
    exact (List.idxOf_lt_length_iff).2 (inducedOrderList_mem π S x)⟩

/-- The fibre cardinality when the relative position is represented by `Fin S.card`. -/
noncomputable def inducedRankFinFiberCard [Fintype (Equiv.Perm α)]
    (S : Finset α) (x : {x // x ∈ S}) (i : Fin S.card) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm α => inducedRankFin π S x = i)).card

theorem inducedRankFinFiberCard_eq [Fintype (Equiv.Perm α)]
    (S : Finset α) (x : {x // x ∈ S}) (i : Fin S.card) :
    inducedRankFinFiberCard S x i = inducedRankFiberCard S x i.val := by
  classical
  unfold inducedRankFinFiberCard inducedRankFiberCard
  have h : ∀ π : Equiv.Perm α,
      inducedRankFin π S x = i ↔ inducedRank π S x = i.val := by
    intro π
    constructor
    · intro hπ
      exact congrArg Fin.val hπ
    · intro hπ
      exact Fin.ext hπ
  simp [h]

theorem inducedRankFinFiberCard_uniform [Fintype (Equiv.Perm α)]
    (S : Finset α) (hS : S.Nonempty) (x : {x // x ∈ S})
    (i j : Fin S.card) :
    inducedRankFinFiberCard S x i = inducedRankFinFiberCard S x j := by
  rw [inducedRankFinFiberCard_eq, inducedRankFinFiberCard_eq]
  exact inducedRank_fiber_card_uniform S hS x i.val j.val i.isLt j.isLt

/-- Exact integer expectation identity for a uniformly random ordering of the ambient
finite type, restricted to a fixed nonempty subset `S`. -/
theorem sum_min_inducedRank [Fintype (Equiv.Perm α)]
    (S : Finset α) (hS : S.Nonempty) (x : {x // x ∈ S}) (d : ℕ) :
    (∑ π : Equiv.Perm α, min d (inducedRank π S x)) * S.card =
      Fintype.card (Equiv.Perm α) * (∑ i : Fin S.card, min d i.val) := by
  classical
  let r : Equiv.Perm α → Fin S.card := fun π => inducedRankFin π S x
  let f : Equiv.Perm α → ℕ := fun π => min d (r π).val
  have hdecomp := Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm α)) r f
  have hsum : (∑ π : Equiv.Perm α, f π) =
      ∑ i : Fin S.card, ∑ π ∈ (Finset.univ : Finset (Equiv.Perm α)) with r π = i, f π := by
    simpa [f] using hdecomp.symm
  have hinner (i : Fin S.card) :
      (∑ π ∈ (Finset.univ : Finset (Equiv.Perm α)) with r π = i, f π) =
        inducedRankFinFiberCard S x i * min d i.val := by
    calc
      (∑ π ∈ (Finset.univ : Finset (Equiv.Perm α)) with r π = i, f π) =
          ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm α => r π = i)), min d i.val := by
            apply Finset.sum_congr rfl
            intro π hπ
            have hπ' := (Finset.mem_filter.mp hπ).2
            simp [f, hπ']
      _ = inducedRankFinFiberCard S x i * min d i.val := by
            simp [inducedRankFinFiberCard, r, f, Nat.mul_comm]
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  let i₀ : Fin S.card := ⟨0, hpos⟩
  have hconst : ∀ i : Fin S.card,
      inducedRankFinFiberCard S x i = inducedRankFinFiberCard S x i₀ := by
    intro i
    exact inducedRankFinFiberCard_uniform S hS x i i₀
  have hsum' : (∑ i : Fin S.card, ∑ π ∈ (Finset.univ : Finset (Equiv.Perm α))
      with r π = i, f π) =
      inducedRankFinFiberCard S x i₀ * (∑ i : Fin S.card, min d i.val) := by
    calc
      _ = ∑ i : Fin S.card, inducedRankFinFiberCard S x i * min d i.val := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hinner i
      _ = ∑ i : Fin S.card, inducedRankFinFiberCard S x i₀ * min d i.val := by
        simp_rw [hconst]
      _ = inducedRankFinFiberCard S x i₀ * (∑ i : Fin S.card, min d i.val) := by
        exact (Finset.mul_sum (Finset.univ : Finset (Fin S.card))
          (fun i => min d i.val) (inducedRankFinFiberCard S x i₀)).symm
  have hcard : S.card * inducedRankFinFiberCard S x i₀ = Fintype.card (Equiv.Perm α) := by
    simpa [inducedRankFinFiberCard_eq, i₀] using
      (inducedRank_fiber_card_mul S x 0 (Nat.zero_lt_of_lt hpos))
  have hsumMain : (∑ π : Equiv.Perm α, min d (r π).val) =
      inducedRankFinFiberCard S x i₀ * (∑ i : Fin S.card, min d i.val) := by
    calc
      (∑ π : Equiv.Perm α, min d (r π).val) =
          ∑ i : Fin S.card, ∑ π ∈ (Finset.univ : Finset (Equiv.Perm α)) with r π = i, f π := by
            simpa [f] using hsum
      _ = inducedRankFinFiberCard S x i₀ * (∑ i : Fin S.card, min d i.val) := hsum'
  have hsumMain' : (∑ π : Equiv.Perm α, min d (inducedRank π S x)) =
      inducedRankFinFiberCard S x i₀ * (∑ i : Fin S.card, min d i.val) := by
    simpa [r, inducedRankFin] using hsumMain
  calc
    (∑ π : Equiv.Perm α, min d (inducedRank π S x)) * S.card =
        (inducedRankFinFiberCard S x i₀ * (∑ i : Fin S.card, min d i.val)) * S.card := by
          rw [hsumMain']
    _ = (S.card * inducedRankFinFiberCard S x i₀) * (∑ i : Fin S.card, min d i.val) := by ring
    _ = Fintype.card (Equiv.Perm α) * (∑ i : Fin S.card, min d i.val) := by rw [hcard]


/-- The finite-type sum over `Fin n` is the corresponding sum over `range n`. -/
theorem sum_fin_eq_sum_range_local (n : ℕ) (g : ℕ → ℕ) :
    (∑ i : Fin n, g i.val) = ∑ j ∈ Finset.range n, g j := by
  classical
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr i.isLt
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro b hb
    exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
  · intro i hi
    rfl

/-- The paper's Lemma 2.4 expectation identity, now for an arbitrary finite ambient type
and an arbitrary fixed subset `S`. -/
theorem sum_min_inducedRank_twice [Fintype (Equiv.Perm α)]
    (S : Finset α) (hS : S.Nonempty) (x : {x // x ∈ S}) (d : ℕ) (hd : d ≤ S.card) :
    2 * ((∑ π : Equiv.Perm α, min d (inducedRank π S x)) * S.card) +
        Fintype.card (Equiv.Perm α) * (d * (d + 1)) =
      2 * Fintype.card (Equiv.Perm α) * d * S.card := by
  have hmain := sum_min_inducedRank S hS x d
  have hsum := sum_fin_eq_sum_range_local S.card (fun j => min d j)
  have hlemma := twice_sum_min d S.card hd
  have hscaled := congrArg (fun z : ℕ => Fintype.card (Equiv.Perm α) * z) hlemma
  calc
    2 * ((∑ π : Equiv.Perm α, min d (inducedRank π S x)) * S.card) +
        Fintype.card (Equiv.Perm α) * (d * (d + 1)) =
      Fintype.card (Equiv.Perm α) *
        (2 * (∑ j ∈ Finset.range S.card, min d j) + d * (d + 1)) := by
          rw [hmain, ← hsum]
          ring
    _ = Fintype.card (Equiv.Perm α) * (2 * d * S.card) := hscaled
    _ = 2 * Fintype.card (Equiv.Perm α) * d * S.card := by ring


/-- The exact rational average of `min d (relative rank)` over all ambient permutations. -/
noncomputable def averageMinInducedRank [Fintype (Equiv.Perm α)]
    (S : Finset α) (x : {x // x ∈ S}) (d : ℕ) : ℚ :=
  (∑ π : Equiv.Perm α, (min d (inducedRank π S x) : ℚ)) /
    (Fintype.card (Equiv.Perm α) : ℚ)

theorem averageMinInducedRank_eq [Fintype (Equiv.Perm α)]
    (S : Finset α) (hS : S.Nonempty) (x : {x // x ∈ S}) (d : ℕ)
    (hd : d ≤ S.card) :
    averageMinInducedRank S x d =
      (d : ℚ) - (d : ℚ) * (d + 1) / (2 * (S.card : ℚ)) := by
  classical
  have hPpos : 0 < Fintype.card (Equiv.Perm α) :=
    Fintype.card_pos_iff.mpr ⟨Equiv.refl α⟩
  have hnpos : 0 < S.card := Finset.card_pos.mpr hS
  have hP : (Fintype.card (Equiv.Perm α) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hPpos)
  have hn : (S.card : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hmain := sum_min_inducedRank_twice S hS x d hd
  have hsumCast :
      (∑ π : Equiv.Perm α, (min d (inducedRank π S x) : ℚ)) =
        ((∑ π : Equiv.Perm α, min d (inducedRank π S x) : ℕ) : ℚ) := by
    simp
  have hq0 : (2 : ℚ) *
      (((∑ π : Equiv.Perm α, min d (inducedRank π S x) : ℕ) : ℚ) * (S.card : ℚ)) +
        (Fintype.card (Equiv.Perm α) : ℚ) * ((d : ℚ) * (d + 1 : ℚ)) =
      2 * (Fintype.card (Equiv.Perm α) : ℚ) * d * (S.card : ℚ) := by
    exact_mod_cast hmain
  have hq : (2 : ℚ) *
      ((∑ π : Equiv.Perm α, (min d (inducedRank π S x) : ℚ)) * (S.card : ℚ)) +
        (Fintype.card (Equiv.Perm α) : ℚ) * ((d : ℚ) * (d + 1 : ℚ)) =
      2 * (Fintype.card (Equiv.Perm α) : ℚ) * d * (S.card : ℚ) := by
    rw [hsumCast]
    exact hq0
  unfold averageMinInducedRank
  field_simp [hP, hn]
  nlinarith [hq]

theorem averageMinInducedRank_ge_of_card_le [Fintype (Equiv.Perm α)]
    (S : Finset α) (hS : S.Nonempty) (x : {x // x ∈ S})
    (d N : ℕ) (hdN : d ≤ N) (hNS : N ≤ S.card) (hN : 0 < N) :
    averageMinInducedRank S x d ≥
      (d : ℚ) - (d : ℚ) * (d + 1) / (2 * (N : ℚ)) := by
  rw [averageMinInducedRank_eq S hS x d (le_trans hdN hNS)]
  have hden : (2 : ℚ) * (N : ℚ) ≤ 2 * (S.card : ℚ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hNS)
  have hdiv := div_le_div_of_nonneg_left
    (show 0 ≤ (d : ℚ) * (d + 1) by positivity)
    (show 0 < (2 : ℚ) * (N : ℚ) by positivity) hden
  linarith


/-- Averaging the one-step estimate over any finite history space.  This is the
finite-sample-space tower step used when the current subset depends on previous rounds
but the next ordering is sampled independently. -/
theorem sum_averageMinInducedRank_ge_of_card_le [Fintype (Equiv.Perm α)]
    {History : Type*} [Fintype History]
    (S : History → Finset α)
    (x : ∀ h, {x // x ∈ S h})
    (hS : ∀ h, (S h).Nonempty)
    (d N : ℕ) (hdN : d ≤ N) (hN : 0 < N)
    (hsize : ∀ h, N ≤ (S h).card) :
    (∑ h : History, averageMinInducedRank (S h) (x h) d) ≥
      (Fintype.card History : ℚ) *
        ((d : ℚ) - (d : ℚ) * (d + 1) / (2 * (N : ℚ))) := by
  calc
    (∑ h : History, averageMinInducedRank (S h) (x h) d) ≥
        ∑ h : History,
          ((d : ℚ) - (d : ℚ) * (d + 1) / (2 * (N : ℚ))) := by
            apply Finset.sum_le_sum
            intro h hh
            exact averageMinInducedRank_ge_of_card_le (S h) (hS h) (x h)
              d N hdN (hsize h) hN
    _ = (Fintype.card History : ℚ) *
          ((d : ℚ) - (d : ℚ) * (d + 1) / (2 * (N : ℚ))) := by
            simp [Finset.sum_const, mul_comm]
            ring



end Thomassen
