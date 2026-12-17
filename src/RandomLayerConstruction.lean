import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Orientation
import InducedOrder
import BernoulliHoeffding
import GraphNeighborBridge

namespace Thomassen

section Helpers

variable {V : Type*}

private lemma card_sdiff_add_card [DecidableEq V] {s t : Finset V} (h : s ⊆ t) :
    (t \ s).card + s.card = t.card := by
  have hdisj : Disjoint (t \ s) s := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    exact (Finset.mem_sdiff.1 hx).2 hxs
  have hunion : (t \ s) ∪ s = t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hxs : x ∈ s
    · constructor
      · rintro (⟨hxt, _⟩ | _)
        · exact hxt
        · exact h hxs
      · intro _; exact Or.inr hxs
    · constructor
      · rintro (⟨hxt, _⟩ | h')
        · exact hxt
        · exact False.elim (hxs h')
      · intro hxt; exact Or.inl ⟨hxt, hxs⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_lt_of_subset_notMem [DecidableEq V]
    {s t : Finset V} {a : V} (hsub : s ⊆ t) (ha : a ∈ t) (hna : a ∉ s) :
    s.card < t.card := by
  have hdisj : Disjoint s {a} := by
    rw [Finset.disjoint_left]
    intro x hxs hxa
    rw [Finset.mem_singleton] at hxa
    exact hna (hxa ▸ hxs)
  have hsub' : s ∪ {a} ⊆ t := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hxs | rfl
    · exact hsub hxs
    · exact ha
  have hle := Finset.card_le_card hsub'
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at hle
  omega

private lemma biUnion_range_succ_eq [DecidableEq V] (f : ℕ → Finset V) (n : ℕ) :
    (Finset.range (n + 1)).biUnion f = (Finset.range n).biUnion f ∪ f n := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hxi⟩
    by_cases h : i = n
    · subst h; exact Or.inr hxi
    · exact Or.inl ⟨i, by omega, hxi⟩
  · rintro (⟨i, hi, hxi⟩ | hxn)
    · exact ⟨i, by omega, hxi⟩
    · exact ⟨n, by omega, hxn⟩

private lemma sym2_mk_right_injective (v : V) :
    Function.Injective (fun u : V => s(v, u)) := by
  intro u₁ u₂ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

/-- Membership characterization for `randomSubset`. -/
theorem mem_randomSubset_iff [Fintype V] (ω : V → Bool) (v : V) :
    v ∈ randomSubset ω ↔ ω v = true := by
  simp [randomSubset]

/-- Membership characterization for `(randomSubset ω)ᶜ`. -/
theorem mem_compl_randomSubset_iff [Fintype V] [DecidableEq V] (ω : V → Bool) (v : V) :
    v ∈ (randomSubset ω)ᶜ ↔ ω v = false := by
  rw [Finset.mem_compl, mem_randomSubset_iff]
  cases ω v <;> simp

private lemma eq_of_sym2_eq_of_orient {G : SimpleGraph V} {A : V → V → Prop}
    (hA : IsOrientation G A) {v₁ u₁ v₂ u₂ : V}
    (h₁ : A v₁ u₁) (h₂ : A v₂ u₂) (heq : s(v₁, u₁) = s(v₂, u₂)) :
    v₁ = v₂ ∧ u₁ = u₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hv, hu⟩ | ⟨hvu, huv⟩
  · exact ⟨hv, hu⟩
  · have h₂' : A u₁ v₁ := by rw [hvu, huv]; exact h₂
    rcases hA.2 v₁ u₁ (hA.1 v₁ u₁ h₁) with ⟨_, hna⟩ | ⟨_, hna⟩
    · exact False.elim (hna h₂')
    · exact False.elim (hna h₁)

end Helpers

section DeterministicSelection

variable {V : Type*}

/-- Deterministically choose a subset of `S` of cardinality `min k S.card`. -/
noncomputable def takeFinset (k : ℕ) (S : Finset V) : Finset V :=
  Classical.choose
    (Finset.exists_subset_card_eq (s := S) (n := min k S.card) (min_le_right k S.card))

theorem takeFinset_subset (k : ℕ) (S : Finset V) : takeFinset k S ⊆ S :=
  (Classical.choose_spec
    (Finset.exists_subset_card_eq (s := S) (n := min k S.card) (min_le_right k S.card))).1

theorem card_takeFinset (k : ℕ) (S : Finset V) : (takeFinset k S).card = min k S.card :=
  (Classical.choose_spec
    (Finset.exists_subset_card_eq (s := S) (n := min k S.card) (min_le_right k S.card))).2

private noncomputable def prevSplit [DecidableEq V] (d : ℕ) (S : Finset V) : ℕ → Finset V
  | 0 => ∅
  | j + 1 => prevSplit d S j ∪ takeFinset d (S \ prevSplit d S j)

/-- The `j`-th greedy disjoint subset of `S` of cardinality at most `d`. -/
noncomputable def splitNat [DecidableEq V] (d : ℕ) (S : Finset V) (j : ℕ) : Finset V :=
  takeFinset d (S \ prevSplit d S j)

private lemma prevSplit_eq_biUnion [DecidableEq V] (d : ℕ) (S : Finset V) (j : ℕ) :
    prevSplit d S j = (Finset.range j).biUnion (splitNat d S) := by
  induction j with
  | zero =>
    ext x
    simp [prevSplit]
  | succ j ih =>
    change prevSplit d S j ∪ splitNat d S j = (Finset.range (j + 1)).biUnion (splitNat d S)
    rw [ih, biUnion_range_succ_eq]

theorem splitNat_eq [DecidableEq V] (d : ℕ) (S : Finset V) (j : ℕ) :
    splitNat d S j = takeFinset d (S \ (Finset.range j).biUnion (splitNat d S)) := by
  rw [splitNat, prevSplit_eq_biUnion]

theorem splitNat_subset [DecidableEq V] (d : ℕ) (S : Finset V) (j : ℕ) :
    splitNat d S j ⊆ S := by
  intro x hx
  exact (Finset.mem_sdiff.1 (takeFinset_subset d (S \ prevSplit d S j) hx)).1

theorem card_splitNat_le [DecidableEq V] (d : ℕ) (S : Finset V) (j : ℕ) :
    (splitNat d S j).card ≤ d := by
  rw [splitNat, card_takeFinset]
  exact min_le_left _ _

private lemma splitNat_disjoint_of_lt [DecidableEq V] (d : ℕ) (S : Finset V)
    {i j : ℕ} (hij : i < j) :
    Disjoint (splitNat d S i) (splitNat d S j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hxnot : x ∉ prevSplit d S j :=
    (Finset.mem_sdiff.1 (takeFinset_subset d (S \ prevSplit d S j) hxj)).2
  rw [prevSplit_eq_biUnion] at hxnot
  exact hxnot (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hij, hxi⟩)

theorem splitNat_disjoint [DecidableEq V] (d : ℕ) (S : Finset V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (splitNat d S i) (splitNat d S j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact splitNat_disjoint_of_lt d S h
  · exact (splitNat_disjoint_of_lt d S h).symm

private lemma prevSplit_subset [DecidableEq V] (d : ℕ) (S : Finset V) (j : ℕ) :
    prevSplit d S j ⊆ S := by
  rw [prevSplit_eq_biUnion]
  intro x hx
  rcases Finset.mem_biUnion.1 hx with ⟨i, _, hxi⟩
  exact splitNat_subset d S i hxi

private lemma card_prevSplit [DecidableEq V] (d : ℕ) (S : Finset V) (j : ℕ) :
    (prevSplit d S j).card = min (j * d) S.card := by
  induction j with
  | zero =>
    simp [prevSplit]
  | succ j ih =>
    have hdisj : Disjoint (prevSplit d S j) (splitNat d S j) := by
      rw [Finset.disjoint_left]
      intro x hxp hxs
      exact (Finset.mem_sdiff.1 (takeFinset_subset d (S \ prevSplit d S j) hxs)).2 hxp
    have hstep : prevSplit d S (j + 1) = prevSplit d S j ∪ splitNat d S j := rfl
    have hsdiff := card_sdiff_add_card (prevSplit_subset d S j)
    have hcur : (splitNat d S j).card = min d (S \ prevSplit d S j).card := by
      rw [splitNat, card_takeFinset]
    have hmul : (j + 1) * d = j * d + d := Nat.succ_mul j d
    rw [hstep, Finset.card_union_of_disjoint hdisj, hcur, ih, hmul]
    omega

/-- Split up to `t * d` elements of `S` into `t` pairwise disjoint layers of size at most `d`. -/
noncomputable def splitIntoLayers [DecidableEq V] (t d : ℕ) (S : Finset V) : Fin t → Finset V :=
  fun j => splitNat d S j.1

theorem splitIntoLayers_subset [DecidableEq V] (t d : ℕ) (S : Finset V) (j : Fin t) :
    splitIntoLayers t d S j ⊆ S :=
  splitNat_subset d S j.1

theorem card_splitIntoLayers_le [DecidableEq V] (t d : ℕ) (S : Finset V) (j : Fin t) :
    (splitIntoLayers t d S j).card ≤ d :=
  card_splitNat_le d S j.1

theorem splitIntoLayers_disjoint [DecidableEq V] (t d : ℕ) (S : Finset V)
    {i j : Fin t} (hij : i ≠ j) :
    Disjoint (splitIntoLayers t d S i) (splitIntoLayers t d S j) :=
  splitNat_disjoint d S (fun h => hij (Fin.ext h))

private lemma biUnion_splitIntoLayers_eq_range [DecidableEq V] (t d : ℕ) (S : Finset V) :
    Finset.univ.biUnion (splitIntoLayers t d S) = (Finset.range t).biUnion (splitNat d S) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, splitIntoLayers]
  constructor
  · rintro ⟨j, hxj⟩
    exact ⟨j.1, j.2, hxj⟩
  · rintro ⟨i, hi, hxi⟩
    exact ⟨⟨i, hi⟩, hxi⟩

theorem card_biUnion_splitIntoLayers [DecidableEq V] (t d : ℕ) (S : Finset V) :
    (Finset.univ.biUnion (splitIntoLayers t d S)).card = min (t * d) S.card := by
  rw [biUnion_splitIntoLayers_eq_range, ← prevSplit_eq_biUnion, card_prevSplit]

end DeterministicSelection

section InsideSelection

variable {V : Type*}

/-- Out-neighbors of `v` lying inside `U(ω)` (empty when `v ∉ U(ω)`). -/
def baseInU [Fintype V] [DecidableEq V] (outN : V → Finset V) (ω : V → Bool) (v : V) : Finset V :=
  if ω v = true then outN v ∩ randomSubset ω else ∅

private noncomputable def prevOutNatAux [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) : ℕ → V → Finset V
  | 0, _ => ∅
  | j + 1, v =>
    prevOutNatAux outN d ω perms j v ∪
      takeFinset d
        ((baseInU outN ω v \ prevOutNatAux outN d ω perms j v).filter
          (fun u => (perms j).symm u < (perms j).symm v))

/-- Out-neighbors of `v` selected in layer `j` relative to a permutation sequence `perms`. -/
noncomputable def layerOutNat [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) : Finset V :=
  takeFinset d
    ((baseInU outN ω v \ prevOutNatAux outN d ω perms j v).filter
      (fun u => (perms j).symm u < (perms j).symm v))

/-- Union of out-neighbors of `v` selected strictly before layer `j`. -/
noncomputable def prevOutNat [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) : Finset V :=
  (Finset.range j).biUnion (fun i => layerOutNat outN d ω perms i v)

/-- Extend a finite family `π : Fin t → Equiv.Perm V` to `ℕ → Equiv.Perm V` by the identity. -/
def extendPerms {t : ℕ} (π : Fin t → Equiv.Perm V) (j : ℕ) : Equiv.Perm V :=
  if h : j < t then π ⟨j, h⟩ else Equiv.refl V

/-- Out-neighbors of `v` selected in layer `j : Fin t`. -/
noncomputable def layerOut [Fintype V] [DecidableEq V] [LinearOrder V] {t : ℕ}
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (j : Fin t) (v : V) : Finset V :=
  layerOutNat outN d ω (extendPerms π) j.1 v

private lemma prevOutNatAux_eq_prevOutNat [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) :
    prevOutNatAux outN d ω perms j v = prevOutNat outN d ω perms j v := by
  induction j with
  | zero =>
    ext x
    simp [prevOutNatAux, prevOutNat]
  | succ j ih =>
    change prevOutNatAux outN d ω perms j v ∪ layerOutNat outN d ω perms j v =
      prevOutNat outN d ω perms (j + 1) v
    rw [ih]
    unfold prevOutNat
    rw [biUnion_range_succ_eq]

theorem layerOutNat_eq [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) :
    layerOutNat outN d ω perms j v =
      takeFinset d
        ((baseInU outN ω v \ prevOutNat outN d ω perms j v).filter
          (fun u => (perms j).symm u < (perms j).symm v)) := by
  rw [layerOutNat, prevOutNatAux_eq_prevOutNat]

theorem layerOutNat_subset_res [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) :
    layerOutNat outN d ω perms j v ⊆ baseInU outN ω v \ prevOutNat outN d ω perms j v := by
  intro u hu
  rw [layerOutNat_eq] at hu
  exact (Finset.mem_filter.1 (takeFinset_subset _ _ hu)).1

theorem layerOutNat_subset_base [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) :
    layerOutNat outN d ω perms j v ⊆ baseInU outN ω v := by
  intro u hu
  exact (Finset.mem_sdiff.1 (layerOutNat_subset_res outN d ω perms j v hu)).1

theorem layerOutNat_lt [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) {u : V}
    (hu : u ∈ layerOutNat outN d ω perms j v) :
    (perms j).symm u < (perms j).symm v := by
  rw [layerOutNat_eq] at hu
  exact (Finset.mem_filter.1 (takeFinset_subset _ _ hu)).2

theorem card_layerOutNat_eq [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) :
    (layerOutNat outN d ω perms j v).card =
      min d ((baseInU outN ω v \ prevOutNat outN d ω perms j v).filter
        (fun u => (perms j).symm u < (perms j).symm v)).card := by
  rw [layerOutNat_eq, card_takeFinset]

theorem card_layerOutNat_le [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) :
    (layerOutNat outN d ω perms j v).card ≤ d := by
  rw [card_layerOutNat_eq]
  exact min_le_left _ _

theorem card_layerOutNat_eq_min_inducedRank [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) :
    (layerOutNat outN d ω perms j v).card =
      min d (inducedRank (perms j)
        (insert v (baseInU outN ω v \ prevOutNat outN d ω perms j v))
        ⟨v, Finset.mem_insert_self _ _⟩) := by
  rw [card_layerOutNat_eq, selectedCount_eq_min_inducedRank]

private lemma layerOutNat_disjoint_of_lt [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) {i j : ℕ} (v : V) (hij : i < j) :
    Disjoint (layerOutNat outN d ω perms i v) (layerOutNat outN d ω perms j v) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  have hunot : u ∉ prevOutNat outN d ω perms j v :=
    (Finset.mem_sdiff.1 (layerOutNat_subset_res outN d ω perms j v huj)).2
  exact hunot (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hij, hui⟩)

theorem layerOutNat_disjoint [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) {i j : ℕ} (v : V) (hij : i ≠ j) :
    Disjoint (layerOutNat outN d ω perms i v) (layerOutNat outN d ω perms j v) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact layerOutNat_disjoint_of_lt outN d ω perms v h
  · exact (layerOutNat_disjoint_of_lt outN d ω perms v h).symm

private lemma prevOutNatAux_congr_lt [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    {perms₁ perms₂ : ℕ → Equiv.Perm V} (j : ℕ) (v : V)
    (h : ∀ i < j, perms₁ i = perms₂ i) :
    prevOutNatAux outN d ω perms₁ j v = prevOutNatAux outN d ω perms₂ j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (fun i hi => h i (by omega))
    have hcur := h j (by omega)
    dsimp only [prevOutNatAux]
    rw [hprev, hcur]

theorem prevOutNat_congr_lt [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    {perms₁ perms₂ : ℕ → Equiv.Perm V} (j : ℕ) (v : V)
    (h : ∀ i < j, perms₁ i = perms₂ i) :
    prevOutNat outN d ω perms₁ j v = prevOutNat outN d ω perms₂ j v := by
  rw [← prevOutNatAux_eq_prevOutNat, ← prevOutNatAux_eq_prevOutNat]
  exact prevOutNatAux_congr_lt outN d ω j v h

theorem layerOutNat_congr_le [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    {perms₁ perms₂ : ℕ → Equiv.Perm V} (j : ℕ) (v : V)
    (h : ∀ i ≤ j, perms₁ i = perms₂ i) :
    layerOutNat outN d ω perms₁ j v = layerOutNat outN d ω perms₂ j v := by
  have hprev := prevOutNat_congr_lt outN d ω j v (fun i hi => h i (by omega))
  have hcur := h j (by omega)
  rw [layerOutNat_eq, layerOutNat_eq, hprev, hcur]

theorem layerOutNat_eq_empty_of_false [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (perms : ℕ → Equiv.Perm V) (j : ℕ) (v : V) (hv : ω v = false) :
    layerOutNat outN d ω perms j v = ∅ := by
  ext u
  constructor
  · intro hu
    have hb := layerOutNat_subset_base outN d ω perms j v hu
    simp [baseInU, hv] at hb
  · intro hu
    simp at hu

theorem extendPerms_apply_of_lt {t : ℕ} (π : Fin t → Equiv.Perm V) {j : ℕ} (hj : j < t) :
    extendPerms π j = π ⟨j, hj⟩ :=
  dif_pos hj

theorem layerOut_subset_base [Fintype V] [DecidableEq V] [LinearOrder V] {t : ℕ}
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (j : Fin t) (v : V) :
    layerOut outN d ω π j v ⊆ baseInU outN ω v :=
  layerOutNat_subset_base outN d ω (extendPerms π) j.1 v

theorem card_layerOut_le [Fintype V] [DecidableEq V] [LinearOrder V] {t : ℕ}
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (j : Fin t) (v : V) :
    (layerOut outN d ω π j v).card ≤ d :=
  card_layerOutNat_le outN d ω (extendPerms π) j.1 v

theorem layerOut_lt [Fintype V] [DecidableEq V] [LinearOrder V] {t : ℕ}
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (j : Fin t) (v : V) {u : V}
    (hu : u ∈ layerOut outN d ω π j v) :
    (π j).symm u < (π j).symm v := by
  have h := layerOutNat_lt outN d ω (extendPerms π) j.1 v hu
  rwa [extendPerms_apply_of_lt π j.2, Fin.eta] at h

theorem layerOut_disjoint [Fintype V] [DecidableEq V] [LinearOrder V] {t : ℕ}
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) {i j : Fin t} (v : V) (hij : i ≠ j) :
    Disjoint (layerOut outN d ω π i v) (layerOut outN d ω π j v) :=
  layerOutNat_disjoint outN d ω (extendPerms π) v (fun h => hij (Fin.ext h))

theorem layerOut_eq_empty_of_false [Fintype V] [DecidableEq V] [LinearOrder V] {t : ℕ}
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (j : Fin t) (v : V) (hv : ω v = false) :
    layerOut outN d ω π j v = ∅ :=
  layerOutNat_eq_empty_of_false outN d ω (extendPerms π) j.1 v hv

end InsideSelection

section EdgeSets

variable {V : Type*}

open scoped Classical in
/-- Classical out-neighborhood finset `outN A v = {u | A v u}`. -/
noncomputable def orientOut [Fintype V] (A : V → V → Prop) (v : V) : Finset V :=
  Finset.univ.filter (fun u => A v u)

theorem mem_orientOut_iff [Fintype V] (A : V → V → Prop) (v u : V) :
    u ∈ orientOut A v ↔ A v u := by
  simp [orientOut]

/-- Undirected edges selected inside `U(ω)` in layer `j`. -/
noncomputable def layerInsideEdges [Fintype V] [DecidableEq V] [LinearOrder V] {t : ℕ}
    (outN : V → Finset V) (d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (j : Fin t) : Finset (Sym2 V) :=
  (randomSubset ω).biUnion (fun v => (layerOut outN d ω π j v).image (fun u => s(v, u)))

/-- Out-neighbors of `w ∈ W(ω)` inside `U(ω)` assigned to layer `j`. -/
noncomputable def layerOutsideOut [Fintype V] [DecidableEq V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool) (j : Fin t) (w : V) : Finset V :=
  if ω w = false then splitIntoLayers t d (outN w ∩ randomSubset ω) j else ∅

/-- Undirected edges between `W(ω)` and `U(ω)` assigned to layer `j`. -/
noncomputable def layerOutsideEdges [Fintype V] [DecidableEq V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool) (j : Fin t) : Finset (Sym2 V) :=
  (randomSubset ω)ᶜ.biUnion (fun w => (layerOutsideOut outN t d ω j w).image (fun u => s(w, u)))

/-- All undirected edges of layer `j`. -/
noncomputable def fullLayerEdges [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (j : Fin t) : Finset (Sym2 V) :=
  layerInsideEdges outN d ω π j ∪ layerOutsideEdges outN t d ω j

/-- Total edge set of the `t`-layer random subgraph `G_0(ω, π)`. -/
noncomputable def allRandomEdges [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fullLayerEdges outN t d ω π)

end EdgeSets

section Claim32

variable {V : Type*}

private lemma mem_layerInsideEdges_spec [Fintype V] [DecidableEq V] [LinearOrder V] {t : ℕ}
    {outN : V → Finset V} {d : ℕ} {ω : V → Bool} {π : Fin t → Equiv.Perm V}
    {j : Fin t} {e : Sym2 V} (he : e ∈ layerInsideEdges outN d ω π j) :
    ∃ v u, ω v = true ∧ ω u = true ∧ u ∈ outN v ∧
      u ∈ layerOut outN d ω π j v ∧ e = s(v, u) := by
  simp only [layerInsideEdges, Finset.mem_biUnion, Finset.mem_image] at he
  rcases he with ⟨v, hv, u, hu, rfl⟩
  have hvt : ω v = true := (mem_randomSubset_iff ω v).1 hv
  have hb := layerOut_subset_base outN d ω π j v hu
  rw [baseInU, if_pos hvt, Finset.mem_inter] at hb
  exact ⟨v, u, hvt, (mem_randomSubset_iff ω u).1 hb.2, hb.1, hu, rfl⟩

private lemma mem_layerOutsideOut_spec [Fintype V] [DecidableEq V]
    {outN : V → Finset V} {t d : ℕ} {ω : V → Bool} {j : Fin t} {w u : V}
    (hu : u ∈ layerOutsideOut outN t d ω j w) :
    ω w = false ∧ ω u = true ∧ u ∈ outN w ∧
      u ∈ splitIntoLayers t d (outN w ∩ randomSubset ω) j := by
  rw [layerOutsideOut] at hu
  by_cases hwf : ω w = false
  · rw [if_pos hwf] at hu
    have hsub := splitIntoLayers_subset t d (outN w ∩ randomSubset ω) j hu
    rw [Finset.mem_inter] at hsub
    exact ⟨hwf, (mem_randomSubset_iff ω u).1 hsub.2, hsub.1, hu⟩
  · rw [if_neg hwf] at hu; simp at hu

private lemma mem_layerOutsideEdges_spec [Fintype V] [DecidableEq V]
    {outN : V → Finset V} {t d : ℕ} {ω : V → Bool} {j : Fin t} {e : Sym2 V}
    (he : e ∈ layerOutsideEdges outN t d ω j) :
    ∃ w u, ω w = false ∧ ω u = true ∧ u ∈ outN w ∧
      u ∈ layerOutsideOut outN t d ω j w ∧ e = s(w, u) := by
  simp only [layerOutsideEdges, Finset.mem_biUnion, Finset.mem_image] at he
  rcases he with ⟨w, _, u, hu, rfl⟩
  rcases mem_layerOutsideOut_spec hu with ⟨hwf, hut, huout, _⟩
  exact ⟨w, u, hwf, hut, huout, hu, rfl⟩

private lemma card_layerOutsideOut_le [Fintype V] [DecidableEq V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool) (j : Fin t) (w : V) :
    (layerOutsideOut outN t d ω j w).card ≤ d := by
  rw [layerOutsideOut]
  by_cases hwf : ω w = false
  · rw [if_pos hwf]; exact card_splitIntoLayers_le t d (outN w ∩ randomSubset ω) j
  · rw [if_neg hwf, Finset.card_empty]; exact Nat.zero_le d

theorem fullLayerEdges_subset_G [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {A : V → V → Prop} (hA : IsOrientation G A)
    {outN : V → Finset V} (houtN : ∀ v u, u ∈ outN v → A v u)
    (t d : ℕ) (ω : V → Bool) (π : Fin t → Equiv.Perm V) (j : Fin t) :
    ∀ e ∈ fullLayerEdges outN t d ω π j, e ∈ G.edgeSet ∧ ¬ e.IsDiag := by
  intro e he
  rw [fullLayerEdges, Finset.mem_union] at he
  rcases he with hin | hout
  · rcases mem_layerInsideEdges_spec hin with ⟨v, u, _, _, huout, _, rfl⟩
    have hedge : s(v, u) ∈ G.edgeSet := by simpa using hA.1 v u (houtN v u huout)
    exact ⟨hedge, G.not_isDiag_of_mem_edgeSet hedge⟩
  · rcases mem_layerOutsideEdges_spec hout with ⟨w, u, _, _, huout, _, rfl⟩
    have hedge : s(w, u) ∈ G.edgeSet := by simpa using hA.1 w u (houtN w u huout)
    exact ⟨hedge, G.not_isDiag_of_mem_edgeSet hedge⟩

theorem layerInside_disjoint_outside [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (i j : Fin t) :
    Disjoint (layerInsideEdges outN d ω π i) (layerOutsideEdges outN t d ω j) := by
  rw [Finset.disjoint_left]
  intro e hin hout
  rcases mem_layerInsideEdges_spec hin with ⟨v, u₁, hvt, hu₁t, _, _, rfl⟩
  rcases mem_layerOutsideEdges_spec hout with ⟨w, _, hwf, _, _, _, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hvw, _⟩ | ⟨_, huw⟩
  · rw [hvw, hwf] at hvt; cases hvt
  · rw [huw, hwf] at hu₁t; cases hu₁t

theorem layerInsideEdges_pairwise_disjoint [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {A : V → V → Prop} (hA : IsOrientation G A)
    {outN : V → Finset V} (houtN : ∀ v u, u ∈ outN v → A v u)
    {t : ℕ} (d : ℕ) (ω : V → Bool) (π : Fin t → Equiv.Perm V)
    {i j : Fin t} (hij : i ≠ j) :
    Disjoint (layerInsideEdges outN d ω π i) (layerInsideEdges outN d ω π j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  rcases mem_layerInsideEdges_spec hi with ⟨v₁, u₁, _, _, hu₁out, hu₁, rfl⟩
  rcases mem_layerInsideEdges_spec hj with ⟨v₂, u₂, _, _, hu₂out, hu₂, heq⟩
  rcases eq_of_sym2_eq_of_orient hA (houtN v₁ u₁ hu₁out) (houtN v₂ u₂ hu₂out) heq with ⟨rfl, rfl⟩
  exact Finset.disjoint_left.1 (layerOut_disjoint outN d ω π v₁ hij) hu₁ hu₂

theorem layerOutsideEdges_pairwise_disjoint [Fintype V] [DecidableEq V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool)
    {i j : Fin t} (hij : i ≠ j) :
    Disjoint (layerOutsideEdges outN t d ω i) (layerOutsideEdges outN t d ω j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  rcases mem_layerOutsideEdges_spec hi with ⟨w₁, _, hw₁f, _, _, hu₁, rfl⟩
  rcases mem_layerOutsideEdges_spec hj with ⟨_, _, _, hu₂t, _, hu₂, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨hwu, _⟩
  · rw [layerOutsideOut, if_pos hw₁f] at hu₁ hu₂
    exact Finset.disjoint_left.1
      (splitIntoLayers_disjoint t d (outN w₁ ∩ randomSubset ω) hij) hu₁ hu₂
  · rw [hwu, hu₂t] at hw₁f; cases hw₁f

theorem fullLayerEdges_pairwise_disjoint [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {A : V → V → Prop} (hA : IsOrientation G A)
    {outN : V → Finset V} (houtN : ∀ v u, u ∈ outN v → A v u)
    (t d : ℕ) (ω : V → Bool) (π : Fin t → Equiv.Perm V) :
    Pairwise (Function.onFun Disjoint (fullLayerEdges outN t d ω π)) := by
  intro i j hij
  change Disjoint (fullLayerEdges outN t d ω π i) (fullLayerEdges outN t d ω π j)
  rw [fullLayerEdges, fullLayerEdges, Finset.disjoint_left]
  intro e hi hj
  rw [Finset.mem_union] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Finset.disjoint_left.1 (layerInsideEdges_pairwise_disjoint hA houtN d ω π hij) hi hj
  · exact Finset.disjoint_left.1 (layerInside_disjoint_outside outN t d ω π i j) hi hj
  · exact Finset.disjoint_left.1 (layerInside_disjoint_outside outN t d ω π j i) hj hi
  · exact Finset.disjoint_left.1 (layerOutsideEdges_pairwise_disjoint outN t d ω hij) hi hj

theorem card_layerInsideEdges [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {A : V → V → Prop} (hA : IsOrientation G A)
    {outN : V → Finset V} (houtN : ∀ v u, u ∈ outN v → A v u)
    {t : ℕ} (d : ℕ) (ω : V → Bool) (π : Fin t → Equiv.Perm V) (j : Fin t) :
    (layerInsideEdges outN d ω π j).card =
      ∑ v ∈ randomSubset ω, (layerOut outN d ω π j v).card := by
  rw [layerInsideEdges, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun v _ =>
      Finset.card_image_of_injective _ (sym2_mk_right_injective v))
  · intro v₁ hv₁ v₂ hv₂ hvne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨u₁, hu₁, rfl⟩
    rcases he₂ with ⟨u₂, hu₂, heq⟩
    have hv₁t : ω v₁ = true := (mem_randomSubset_iff ω v₁).1 (Finset.mem_coe.1 hv₁)
    have hv₂t : ω v₂ = true := (mem_randomSubset_iff ω v₂).1 (Finset.mem_coe.1 hv₂)
    have hb₁ := layerOut_subset_base outN d ω π j v₁ hu₁
    have hb₂ := layerOut_subset_base outN d ω π j v₂ hu₂
    rw [baseInU, if_pos hv₁t, Finset.mem_inter] at hb₁
    rw [baseInU, if_pos hv₂t, Finset.mem_inter] at hb₂
    exact hvne (eq_of_sym2_eq_of_orient hA (houtN v₁ u₁ hb₁.1) (houtN v₂ u₂ hb₂.1) heq.symm).1

theorem card_allRandomEdges [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {A : V → V → Prop} (hA : IsOrientation G A)
    {outN : V → Finset V} (houtN : ∀ v u, u ∈ outN v → A v u)
    (t d : ℕ) (ω : V → Bool) (π : Fin t → Equiv.Perm V) :
    (allRandomEdges outN t d ω π).card =
      (∑ j : Fin t, ∑ v ∈ randomSubset ω, (layerOut outN d ω π j v).card) +
        ∑ w ∈ (randomSubset ω)ᶜ, min (t * d) (outN w ∩ randomSubset ω).card := by
  have hsplit :
      allRandomEdges outN t d ω π =
        Finset.univ.biUnion (layerInsideEdges outN d ω π) ∪
          Finset.univ.biUnion (layerOutsideEdges outN t d ω) := by
    ext e
    simp only [allRandomEdges, fullLayerEdges, Finset.mem_biUnion, Finset.mem_union,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => h.elim (fun hi => Or.inl ⟨j, hi⟩) (fun ho => Or.inr ⟨j, ho⟩),
           fun h => h.elim (fun ⟨j, hi⟩ => ⟨j, Or.inl hi⟩) (fun ⟨j, ho⟩ => ⟨j, Or.inr ho⟩)⟩
  have hdisj :
      Disjoint (Finset.univ.biUnion (layerInsideEdges outN d ω π))
        (Finset.univ.biUnion (layerOutsideEdges outN t d ω)) := by
    rw [Finset.disjoint_left]
    intro e hin hout
    rcases Finset.mem_biUnion.1 hin with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.1 hout with ⟨j, _, hj⟩
    exact Finset.disjoint_left.1 (layerInside_disjoint_outside outN t d ω π i j) hi hj
  have hinCard :
      (Finset.univ.biUnion (layerInsideEdges outN d ω π)).card =
        ∑ j : Fin t, ∑ v ∈ randomSubset ω, (layerOut outN d ω π j v).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun j _ => card_layerInsideEdges hA houtN d ω π j)
    · intro i _ j _ hij; exact layerInsideEdges_pairwise_disjoint hA houtN d ω π hij
  have houtEq :
      Finset.univ.biUnion (layerOutsideEdges outN t d ω) =
        (randomSubset ω)ᶜ.biUnion (fun w =>
          (Finset.univ.biUnion (fun j : Fin t =>
            layerOutsideOut outN t d ω j w)).image (fun u => s(w, u))) := by
    ext e
    simp only [layerOutsideEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, w, hw, u, hu, he⟩ => ⟨w, hw, u, ⟨j, hu⟩, he⟩,
           fun ⟨w, hw, u, ⟨j, hu⟩, he⟩ => ⟨j, w, hw, u, hu, he⟩⟩
  have houtCard :
      (Finset.univ.biUnion (layerOutsideEdges outN t d ω)).card =
        ∑ w ∈ (randomSubset ω)ᶜ, min (t * d) (outN w ∩ randomSubset ω).card := by
    rw [houtEq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [Finset.card_image_of_injective _ (sym2_mk_right_injective w)]
      have hwf : ω w = false := (mem_compl_randomSubset_iff ω w).1 hw
      have hfun : (fun j : Fin t => layerOutsideOut outN t d ω j w) =
          splitIntoLayers t d (outN w ∩ randomSubset ω) := by
        funext j; rw [layerOutsideOut, if_pos hwf]
      rw [hfun, card_biUnion_splitIntoLayers]
    · intro w₁ hw₁ _ _ hwne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rw [Finset.mem_image] at he₁ he₂
      rcases he₁ with ⟨_, _, rfl⟩
      rcases he₂ with ⟨_, hu₂, heq⟩
      rcases Finset.mem_biUnion.1 hu₂ with ⟨_, _, hu₂j⟩
      have hw₁f : ω w₁ = false := (mem_compl_randomSubset_iff ω w₁).1 (Finset.mem_coe.1 hw₁)
      have hu₂t : ω _ = true := (mem_layerOutsideOut_spec hu₂j).2.1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hww, _⟩ | ⟨_, hwu⟩
      · exact hwne hww.symm
      · rw [hwu, hw₁f] at hu₂t; cases hu₂t
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hinCard, houtCard]

private def ordRank [Fintype V] [LinearOrder V] (a : V) : ℕ :=
  (Finset.univ.filter (fun u : V => u < a)).card

private lemma ordRank_lt_card [Fintype V] [LinearOrder V] (a : V) :
    ordRank a < Fintype.card V := by
  rw [ordRank, ← Finset.card_univ]
  exact card_lt_of_subset_notMem (fun _ _ => Finset.mem_univ _) (Finset.mem_univ a) (by simp)

private lemma ordRank_strictMono [Fintype V] [LinearOrder V] {a b : V} (hab : a < b) :
    ordRank a < ordRank b := by
  refine card_lt_of_subset_notMem (a := a) ?_ (by simp [hab]) (by simp)
  intro u hu; rw [Finset.mem_filter] at hu ⊢
  exact ⟨Finset.mem_univ _, lt_trans hu.2 hab⟩

private lemma ordRank_lt_iff [Fintype V] [LinearOrder V] (a b : V) :
    ordRank a < ordRank b ↔ a < b :=
  ⟨fun h => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · omega
    · have := ordRank_strictMono hba; omega,
   ordRank_strictMono⟩

private lemma ordRank_injective [Fintype V] [LinearOrder V] :
    Function.Injective (ordRank : V → ℕ) := by
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hba
  · have := ordRank_strictMono hab; omega
  · exact hab
  · have := ordRank_strictMono hba; omega

/-- Injective vertex ordering for layer `j`: `U(ω)` ordered by `(π j).symm`, then `W(ω)`. -/
def layerOrd [Fintype V] [LinearOrder V] {t : ℕ}
    (ω : V → Bool) (π : Fin t → Equiv.Perm V) (j : Fin t) (v : V) : ℕ :=
  if ω v = true then ordRank ((π j).symm v) else Fintype.card V + ordRank v

theorem layerOrd_injective [Fintype V] [LinearOrder V] {t : ℕ}
    (ω : V → Bool) (π : Fin t → Equiv.Perm V) (j : Fin t) :
    Function.Injective (layerOrd ω π j) := by
  intro a b h
  rw [layerOrd, layerOrd] at h
  by_cases ha : ω a = true <;> by_cases hb : ω b = true
  · rw [if_pos ha, if_pos hb] at h; exact (π j).symm.injective (ordRank_injective h)
  · rw [if_pos ha, if_neg hb] at h; have := ordRank_lt_card ((π j).symm a); omega
  · rw [if_neg ha, if_pos hb] at h; have := ordRank_lt_card ((π j).symm b); omega
  · rw [if_neg ha, if_neg hb] at h; exact ordRank_injective (by omega)

theorem fullLayerEdges_backward_card_le_d [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) (j : Fin t) (v : V) :
    (Finset.univ.filter (fun u =>
      s(v, u) ∈ fullLayerEdges outN t d ω π j ∧
        layerOrd ω π j u < layerOrd ω π j v)).card ≤ d := by
  cases hv : ω v with
  | false =>
    have hsub :
        Finset.univ.filter (fun u =>
          s(v, u) ∈ fullLayerEdges outN t d ω π j ∧
            layerOrd ω π j u < layerOrd ω π j v) ⊆ layerOutsideOut outN t d ω j v := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨he, _⟩
      rw [fullLayerEdges, Finset.mem_union] at he
      rcases he with hin | hout
      · rcases mem_layerInsideEdges_spec hin with ⟨_, _, hv't, hu't, _, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvv, _⟩ | ⟨hvu, _⟩
        · rw [hvv, hv't] at hv; cases hv
        · rw [hvu, hu't] at hv; cases hv
      · rcases mem_layerOutsideEdges_spec hout with ⟨_, _, _, hu't, _, hu', heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvw, huu⟩ | ⟨hvu, _⟩
        · rw [hvw, huu]; exact hu'
        · rw [hvu, hu't] at hv; cases hv
    exact le_trans (Finset.card_le_card hsub) (card_layerOutsideOut_le outN t d ω j v)
  | true =>
    have hsub :
        Finset.univ.filter (fun u =>
          s(v, u) ∈ fullLayerEdges outN t d ω π j ∧
            layerOrd ω π j u < layerOrd ω π j v) ⊆ layerOut outN d ω π j v := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨he, hord⟩
      have hut : ω u = true := by
        by_cases h : ω u = true
        · exact h
        · rw [layerOrd, layerOrd, if_neg h, if_pos hv] at hord
          have := ordRank_lt_card ((π j).symm v); omega
      have hplt : (π j).symm u < (π j).symm v := by
        rw [layerOrd, layerOrd, if_pos hut, if_pos hv, ordRank_lt_iff] at hord; exact hord
      rw [fullLayerEdges, Finset.mem_union] at he
      rcases he with hin | hout
      · rcases mem_layerInsideEdges_spec hin with ⟨_, _, _, _, _, hu', heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvv, huu⟩ | ⟨hvu, huv⟩
        · rw [hvv, huu]; exact hu'
        · have hvmem : v ∈ layerOut outN d ω π j u := by rw [hvu, huv]; exact hu'
          exact False.elim (lt_asymm hplt (layerOut_lt outN d ω π j u hvmem))
      · rcases mem_layerOutsideEdges_spec hout with ⟨_, _, hw'f, _, _, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvw, _⟩ | ⟨_, huw⟩
        · rw [hvw, hw'f] at hv; cases hv
        · rw [huw, hw'f] at hut; cases hut
    exact le_trans (Finset.card_le_card hsub) (card_layerOut_le outN d ω π j v)

theorem card_allRandomEdges_le_without_outside [Fintype V] [DecidableEq V] [LinearOrder V]
    (outN : V → Finset V) (t d : ℕ) (ω : V → Bool)
    (π : Fin t → Equiv.Perm V) {w : V} (hw : w ∈ (randomSubset ω)ᶜ) :
    (allRandomEdges outN t d ω π).card ≤
      ((allRandomEdges outN t d ω π).filter (fun e => w ∉ e)).card + t * d := by
  have hwf : ω w = false := (mem_compl_randomSubset_iff ω w).1 hw
  have hpart :
      (allRandomEdges outN t d ω π).card =
        ((allRandomEdges outN t d ω π).filter (fun e => w ∉ e)).card +
          ((allRandomEdges outN t d ω π).filter (fun e => w ∈ e)).card := by
    have hdisj :
        Disjoint ((allRandomEdges outN t d ω π).filter (fun e => w ∉ e))
          ((allRandomEdges outN t d ω π).filter (fun e => w ∈ e)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have hunion :
        (allRandomEdges outN t d ω π).filter (fun e => w ∉ e) ∪
          (allRandomEdges outN t d ω π).filter (fun e => w ∈ e) =
          allRandomEdges outN t d ω π := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hwe : w ∈ e
      · exact ⟨fun h => h.elim And.left And.left, fun he => Or.inr ⟨he, hwe⟩⟩
      · exact ⟨fun h => h.elim And.left And.left, fun he => Or.inl ⟨he, hwe⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsub :
      (allRandomEdges outN t d ω π).filter (fun e => w ∈ e) ⊆
        (Finset.univ.biUnion (splitIntoLayers t d (outN w ∩ randomSubset ω))).image
          (fun u => s(w, u)) := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨hall, hwe⟩
    rcases Finset.mem_biUnion.1 hall with ⟨j, _, hj⟩
    rw [fullLayerEdges, Finset.mem_union] at hj
    rcases hj with hin | hout
    · rcases mem_layerInsideEdges_spec hin with ⟨_, _, hvt, hut, _, _, rfl⟩
      rw [Sym2.mem_iff] at hwe
      rcases hwe with hwv | hwu
      · rw [hwv, hvt] at hwf; cases hwf
      · rw [hwu, hut] at hwf; cases hwf
    · rcases mem_layerOutsideEdges_spec hout with ⟨_, u, _, hut, _, hu, rfl⟩
      rw [Sym2.mem_iff] at hwe
      rcases hwe with hww | hwu
      · rw [← hww] at hu; rw [layerOutsideOut, if_pos hwf] at hu
        exact Finset.mem_image.2 ⟨u, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hu⟩, by rw [hww]⟩
      · rw [hwu, hut] at hwf; cases hwf
  have hinc :
      ((allRandomEdges outN t d ω π).filter (fun e => w ∈ e)).card ≤ t * d := by
    calc ((allRandomEdges outN t d ω π).filter (fun e => w ∈ e)).card
        ≤ ((Finset.univ.biUnion (splitIntoLayers t d (outN w ∩ randomSubset ω))).image
            (fun u => s(w, u))).card := Finset.card_le_card hsub
      _ = (Finset.univ.biUnion (splitIntoLayers t d (outN w ∩ randomSubset ω))).card :=
            Finset.card_image_of_injective _ (sym2_mk_right_injective w)
      _ = min (t * d) (outN w ∩ randomSubset ω).card :=
            card_biUnion_splitIntoLayers t d (outN w ∩ randomSubset ω)
      _ ≤ t * d := min_le_left _ _
  omega

end Claim32

end Thomassen
