import Orientation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Thomassen

variable {V : Type*} [Fintype V]

/-! ### Outdegrees, in-neighborhoods, and basic orientation identities -/

noncomputable def outdegree (A : V → V → Prop) (v : V) : ℕ :=
  by classical exact (Finset.univ.filter (fun u => A v u)).card

noncomputable def outNeighbors (A : V → V → Prop) (v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun u => A v u)

noncomputable def inNeighbors (A : V → V → Prop) (v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun u => A u v)

theorem mem_outNeighbors {A : V → V → Prop} {u v : V} :
    u ∈ outNeighbors A v ↔ A v u := by
  simp [outNeighbors]

theorem mem_inNeighbors {A : V → V → Prop} {u v : V} :
    u ∈ inNeighbors A v ↔ A u v := by
  simp [inNeighbors]

theorem outdegree_eq_card_outNeighbors (A : V → V → Prop) (v : V) :
    outdegree A v = (outNeighbors A v).card := by
  unfold outdegree outNeighbors
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

theorem indegree_eq_card_inNeighbors (A : V → V → Prop) (v : V) :
    indegree A v = (inNeighbors A v).card := by
  unfold indegree inNeighbors
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

theorem IsOrientation.not_symm {G : SimpleGraph V} {A : V → V → Prop}
    (hA : IsOrientation G A) {u v : V} (h : A u v) : ¬ A v u := by
  rcases hA.2 u v (hA.1 u v h) with ⟨_, hvu⟩ | ⟨_, huv⟩
  · exact hvu
  · exact (huv h).elim

theorem IsOrientation.ne_of_arc {G : SimpleGraph V} {A : V → V → Prop}
    (hA : IsOrientation G A) {u v : V} (h : A u v) : u ≠ v :=
  G.ne_of_adj (hA.1 u v h)

theorem IsOrientation.irrefl {G : SimpleGraph V} {A : V → V → Prop}
    (hA : IsOrientation G A) (v : V) : ¬ A v v :=
  fun h => hA.ne_of_arc h rfl

theorem not_mem_outNeighbors {G : SimpleGraph V} {A : V → V → Prop}
    (hA : IsOrientation G A) (v : V) : v ∉ outNeighbors A v := by
  rw [mem_outNeighbors]
  exact hA.irrefl v

theorem outdegree_add_indegree_eq_degree {G : SimpleGraph V} {A : V → V → Prop}
    (hA : IsOrientation G A) (v : V) [Fintype (G.neighborSet v)] :
    outdegree A v + indegree A v = G.degree v := by
  classical
  rw [outdegree_eq_card_outNeighbors, indegree_eq_card_inNeighbors,
    ← G.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (outNeighbors A v) (inNeighbors A v) := by
    rw [Finset.disjoint_left]
    intro u huout huin
    exact hA.not_symm (mem_outNeighbors.mp huout) (mem_inNeighbors.mp huin)
  rw [← Finset.card_union_of_disjoint hdisj]
  apply congrArg Finset.card
  ext u
  simp only [Finset.mem_union, mem_outNeighbors, mem_inNeighbors, G.mem_neighborFinset]
  constructor
  · rintro (h | h)
    · exact hA.1 v u h
    · exact (G.adj_comm _ _).mp (hA.1 u v h)
  · intro hadj
    rcases hA.2 v u hadj with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h

/-! ### Finite representation of orientations and quadratic potential -/

def Dir (G : SimpleGraph V) : Type _ :=
  G.edgeSet → Bool

instance instNonemptyDir (G : SimpleGraph V) : Nonempty (Dir G) :=
  ⟨fun _ => false⟩

noncomputable instance instFintypeDir (G : SimpleGraph V) : Fintype (Dir G) := by
  classical
  let S : Finset (Sym2 V) := Finset.univ.image (fun p : V × V => s(p.1, p.2))
  letI : Fintype (Sym2 V) :=
    ⟨S, Sym2.ind fun a b => Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩⟩
  letI : Fintype G.edgeSet := Subtype.fintype (fun e : Sym2 V => e ∈ G.edgeSet)
  exact (inferInstance : Fintype (G.edgeSet → Bool))

def dirArc (G : SimpleGraph V) (dir : Dir G) (u v : V) : Prop :=
  ∃ h : s(u, v) ∈ G.edgeSet,
    (dir ⟨s(u, v), h⟩ = false ∧ s(u, v).out = (u, v)) ∨
    (dir ⟨s(u, v), h⟩ = true ∧ s(u, v).out = (v, u))

theorem dirArc_mem_edgeSet {G : SimpleGraph V} {dir : Dir G} {u v : V}
    (h : dirArc G dir u v) : s(u, v) ∈ G.edgeSet := by
  rcases h with ⟨he, _⟩
  exact he

private theorem sym2_out_cases (u v : V) :
    s(u, v).out = (u, v) ∨ s(u, v).out = (v, u) := by
  have h : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq s(u, v)
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)

theorem dirArc_isOrientation (G : SimpleGraph V) (dir : Dir G) :
    IsOrientation G (dirArc G dir) := by
  constructor
  · intro u v h
    exact G.mem_edgeSet.mp (dirArc_mem_edgeSet h)
  · intro u v hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    have huv : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
    have hvu : s(v, u) ∈ G.edgeSet := G.mem_edgeSet.mpr ((G.adj_comm _ _).mp hadj)
    have hswap : (⟨s(v, u), hvu⟩ : G.edgeSet) = ⟨s(u, v), huv⟩ := Subtype.ext Sym2.eq_swap
    have hout_swap : s(v, u).out = s(u, v).out := congrArg (fun z : Sym2 V => z.out) Sym2.eq_swap
    have hnot_both : dirArc G dir u v → dirArc G dir v u → False := by
      rintro ⟨h1, c1⟩ ⟨h2, c2⟩
      have heq : (⟨s(v, u), h2⟩ : G.edgeSet) = ⟨s(u, v), h1⟩ := Subtype.ext Sym2.eq_swap
      rw [hout_swap, heq] at c2
      rcases c1 with ⟨hd1, ho1⟩ | ⟨hd1, ho1⟩ <;> rcases c2 with ⟨hd2, ho2⟩ | ⟨hd2, ho2⟩
      · exact hne (congrArg Prod.fst (ho1.symm.trans ho2))
      · rw [hd1] at hd2; cases hd2
      · rw [hd1] at hd2; cases hd2
      · exact hne (congrArg Prod.fst (ho2.symm.trans ho1))
    have hor : dirArc G dir u v ∨ dirArc G dir v u := by
      rcases sym2_out_cases u v with ho | ho
      · cases hd : dir ⟨s(u, v), huv⟩ with
        | false => exact Or.inl ⟨huv, Or.inl ⟨hd, ho⟩⟩
        | true => exact Or.inr ⟨hvu, Or.inr ⟨by rwa [hswap], by rwa [hout_swap]⟩⟩
      · cases hd : dir ⟨s(u, v), huv⟩ with
        | false => exact Or.inr ⟨hvu, Or.inl ⟨by rwa [hswap], by rwa [hout_swap]⟩⟩
        | true => exact Or.inl ⟨huv, Or.inr ⟨hd, ho⟩⟩
    rcases hor with h | h
    · exact Or.inl ⟨h, hnot_both h⟩
    · exact Or.inr ⟨h, fun h' => hnot_both h' h⟩

noncomputable def potential (G : SimpleGraph V) (dir : Dir G) : ℕ :=
  ∑ v : V, ((indegree (dirArc G dir) v) ^ 2 + (outdegree (dirArc G dir) v) ^ 2)

def revDir {G : SimpleGraph V} (dir : Dir G) : Dir G :=
  fun e => !dir e

theorem dirArc_revDir_iff {G : SimpleGraph V} (dir : Dir G) (u v : V) :
    dirArc G (revDir dir) u v ↔ dirArc G dir v u := by
  have h1 : ∀ (d : Dir G) (a b : V), dirArc G (revDir d) a b → dirArc G d b a := by
    intro d a b hab_arc
    rcases hab_arc with ⟨hab, hc⟩
    have hba : s(b, a) ∈ G.edgeSet := by rwa [Sym2.eq_swap]
    have hswap : (⟨s(b, a), hba⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ := Subtype.ext Sym2.eq_swap
    have hout : s(b, a).out = s(a, b).out := congrArg (fun z : Sym2 V => z.out) Sym2.eq_swap
    refine ⟨hba, ?_⟩
    rcases hc with ⟨hd, ho⟩ | ⟨hd, ho⟩
    · dsimp only [revDir] at hd
      cases hb : d ⟨s(a, b), hab⟩ with
      | false => rw [hb] at hd; cases hd
      | true => exact Or.inr ⟨by rwa [hswap], by rwa [hout]⟩
    · dsimp only [revDir] at hd
      cases hb : d ⟨s(a, b), hab⟩ with
      | false => exact Or.inl ⟨by rwa [hswap], by rwa [hout]⟩
      | true => rw [hb] at hd; cases hd
  constructor
  · exact h1 dir u v
  · intro h
    have hrev : revDir (revDir dir) = dir := funext fun e => Bool.not_not (dir e)
    rw [← hrev] at h
    exact h1 (revDir dir) v u h

theorem indegree_revDir {G : SimpleGraph V} (dir : Dir G) (v : V) :
    indegree (dirArc G (revDir dir)) v = outdegree (dirArc G dir) v := by
  rw [indegree_eq_card_inNeighbors, outdegree_eq_card_outNeighbors]
  exact congrArg Finset.card
    (Finset.ext fun _ => by simp [mem_inNeighbors, mem_outNeighbors, dirArc_revDir_iff])

theorem outdegree_revDir {G : SimpleGraph V} (dir : Dir G) (v : V) :
    outdegree (dirArc G (revDir dir)) v = indegree (dirArc G dir) v := by
  rw [outdegree_eq_card_outNeighbors, indegree_eq_card_inNeighbors]
  exact congrArg Finset.card
    (Finset.ext fun _ => by simp [mem_outNeighbors, mem_inNeighbors, dirArc_revDir_iff])

theorem potential_revDir (G : SimpleGraph V) (dir : Dir G) :
    potential G (revDir dir) = potential G dir := by
  unfold potential
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [indegree_revDir, outdegree_revDir, add_comm]

/-! ### Directed-cut sum over `ℤ` -/

theorem directed_cut_sum [DecidableEq V] (A : V → V → Prop)
    [hdec : DecidablePred fun p : V × V => A p.1 p.2] (R : Finset V) :
    ∑ v ∈ R, ((indegree A v : ℤ) - (outdegree A v : ℤ)) =
      (((Rᶜ ×ˢ R).filter (fun p => A p.1 p.2)).card : ℤ) -
      (((R ×ˢ Rᶜ).filter (fun p => A p.1 p.2)).card : ℤ) := by
  have hsum_in :
      ∑ v ∈ R, indegree A v = ((Finset.univ ×ˢ R).filter (fun p => A p.1 p.2)).card := by
    letI : ∀ u v, Decidable (A u v) := fun u v => hdec (u, v)
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [indegree_eq_card_inNeighbors]
    have h : (inNeighbors A v).card = (Finset.univ.filter (fun u => A u v)).card :=
      congrArg Finset.card (Finset.ext fun _ => by simp [mem_inNeighbors])
    rw [h, Finset.card_filter]
  have hsum_out :
      ∑ v ∈ R, outdegree A v = ((R ×ˢ Finset.univ).filter (fun p => A p.1 p.2)).card := by
    letI : ∀ u v, Decidable (A u v) := fun u v => hdec (u, v)
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [outdegree_eq_card_outNeighbors]
    have h : (outNeighbors A v).card = (Finset.univ.filter (fun u => A v u)).card :=
      congrArg Finset.card (Finset.ext fun _ => by simp [mem_outNeighbors])
    rw [h, Finset.card_filter]
  have hsplit_in :
      ((Finset.univ ×ˢ R).filter (fun p => A p.1 p.2)).card =
      ((Rᶜ ×ˢ R).filter (fun p => A p.1 p.2)).card +
      ((R ×ˢ R).filter (fun p => A p.1 p.2)).card := by
    have hdisj : Disjoint ((Rᶜ ×ˢ R).filter (fun p => A p.1 p.2))
        ((R ×ˢ R).filter (fun p => A p.1 p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp1 hp2
      exact hp1.1.1 hp2.1.1
    rw [← Finset.card_union_of_disjoint hdisj]
    apply congrArg Finset.card
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_compl,
      Finset.mem_univ, true_and]
    by_cases ha : a ∈ R <;> simp [ha]
  have hsplit_out :
      ((R ×ˢ Finset.univ).filter (fun p => A p.1 p.2)).card =
      ((R ×ˢ Rᶜ).filter (fun p => A p.1 p.2)).card +
      ((R ×ˢ R).filter (fun p => A p.1 p.2)).card := by
    have hdisj : Disjoint ((R ×ˢ Rᶜ).filter (fun p => A p.1 p.2))
        ((R ×ˢ R).filter (fun p => A p.1 p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp1 hp2
      exact hp1.1.2 hp2.1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    apply congrArg Finset.card
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_compl,
      Finset.mem_univ, and_true]
    by_cases hb : b ∈ R <;> simp [hb]
  have hcast : ∀ (f : V → ℕ), (∑ v ∈ R, (f v : ℤ)) = ((∑ v ∈ R, f v : ℕ) : ℤ) := by
    intro f
    refine Finset.induction_on R (by simp) fun a s ha ih => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]
  have hi := hcast (indegree A)
  have ho := hcast (outdegree A)
  rw [Finset.sum_sub_distrib, hi, ho, hsum_in, hsum_out,
    hsplit_in, hsplit_out, Nat.cast_add, Nat.cast_add]
  ring

theorem sum_indegree_sub_outdegree_le_zero (A : V → V → Prop) (R : Finset V)
    (hno : ∀ x y, x ∉ R → y ∈ R → ¬ A x y) :
    ∑ v ∈ R, ((indegree A v : ℤ) - (outdegree A v : ℤ)) ≤ 0 := by
  classical
  rw [directed_cut_sum A R]
  have hempty : (Rᶜ ×ˢ R).filter (fun p => A p.1 p.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Finset.mem_compl] at hxy
    exact hno x y hxy.1 hxy.2
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  have hnn : (0 : ℤ) ≤ ((R ×ˢ Rᶜ).filter (fun p => A p.1 p.2)).card := Nat.cast_nonneg _
  linarith

/-! ### Single-edge flips and simple directed path reversal -/

noncomputable def flipEdge {G : SimpleGraph V} (dir : Dir G) (e : G.edgeSet) : Dir G :=
  by classical exact fun e' => if e' = e then !dir e' else dir e'

private theorem revDir_flipEdge {G : SimpleGraph V} (dir : Dir G) (e : G.edgeSet) :
    revDir (flipEdge dir e) = flipEdge (revDir dir) e := by
  funext e'
  rcases Classical.em (e' = e) with h | h <;> simp [revDir, flipEdge, h]

private theorem dirArc_flipEdge_of_ne {G : SimpleGraph V} {dir : Dir G} {e : G.edgeSet}
    {u v : V} (hne : s(u, v) ≠ e.1) :
    dirArc G (flipEdge dir e) u v ↔ dirArc G dir u v := by
  have hfe : ∀ h : s(u, v) ∈ G.edgeSet,
      flipEdge dir e ⟨s(u, v), h⟩ = dir ⟨s(u, v), h⟩ := by
    intro h
    have : (⟨s(u, v), h⟩ : G.edgeSet) ≠ e := fun heq => hne (congrArg Subtype.val heq)
    simp [flipEdge, this]
  unfold dirArc
  constructor <;> rintro ⟨h, hc⟩ <;> refine ⟨h, ?_⟩
  · rwa [hfe h] at hc
  · rwa [hfe h]

private theorem dirArc_flipEdge_self {G : SimpleGraph V} {dir : Dir G} {x y : V}
    (hxy : dirArc G dir x y) :
    dirArc G (flipEdge dir ⟨s(x, y), dirArc_mem_edgeSet hxy⟩) y x := by
  rcases hxy with ⟨h, hc⟩
  have hyx : s(y, x) ∈ G.edgeSet := by rwa [Sym2.eq_swap]
  have hswap : (⟨s(y, x), hyx⟩ : G.edgeSet) = ⟨s(x, y), h⟩ := Subtype.ext Sym2.eq_swap
  have hout : s(y, x).out = s(x, y).out := congrArg (fun z : Sym2 V => z.out) Sym2.eq_swap
  have hflip : flipEdge dir ⟨s(x, y), h⟩ ⟨s(y, x), hyx⟩ = !dir ⟨s(x, y), h⟩ := by
    rw [hswap]
    simp [flipEdge]
  refine ⟨hyx, ?_⟩
  rcases hc with ⟨hd, ho⟩ | ⟨hd, ho⟩
  · exact Or.inr ⟨by simp [hflip, hd], by rwa [hout]⟩
  · exact Or.inl ⟨by simp [hflip, hd], by rwa [hout]⟩

theorem dirArc_flipEdge_iff {G : SimpleGraph V} {dir : Dir G} {x y : V}
    (hxy : dirArc G dir x y) (u v : V) :
    dirArc G (flipEdge dir ⟨s(x, y), dirArc_mem_edgeSet hxy⟩) u v ↔
      (u = y ∧ v = x) ∨ (dirArc G dir u v ∧ ¬ (u = x ∧ v = y)) := by
  have hyx' := dirArc_flipEdge_self hxy
  have hA := dirArc_isOrientation G dir
  have hA' := dirArc_isOrientation G (flipEdge dir ⟨s(x, y), dirArc_mem_edgeSet hxy⟩)
  constructor
  · intro huv'
    rcases Classical.em (s(u, v) = s(x, y)) with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hA'.not_symm hyx' huv').elim
      · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨(dirArc_flipEdge_of_ne he).mp huv', ?_⟩
      rintro ⟨rfl, rfl⟩
      exact he rfl
  · rintro (⟨rfl, rfl⟩ | ⟨huv, hne⟩)
    · exact hyx'
    · have he : s(u, v) ≠ s(x, y) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne ⟨rfl, rfl⟩
        · exact hA.not_symm hxy huv
      exact (dirArc_flipEdge_of_ne he).mpr huv

private theorem flipEdge_indegree [DecidableEq V] {G : SimpleGraph V} {dir : Dir G} {x y : V}
    (hxy : dirArc G dir x y) (v : V) :
    (indegree (dirArc G (flipEdge dir ⟨s(x, y), dirArc_mem_edgeSet hxy⟩)) v : ℤ) =
      (indegree (dirArc G dir) v : ℤ) + (if v = x then 1 else 0) - (if v = y then 1 else 0) := by
  have hA := dirArc_isOrientation G dir
  have hne : x ≠ y := hA.ne_of_arc hxy
  have hiff := dirArc_flipEdge_iff hxy
  set A := dirArc G dir
  set A' := dirArc G (flipEdge dir ⟨s(x, y), dirArc_mem_edgeSet hxy⟩)
  rw [indegree_eq_card_inNeighbors, indegree_eq_card_inNeighbors]
  by_cases hvx : v = x
  · have hvy : v ≠ y := fun h => hne (hvx.symm.trans h)
    have hset : inNeighbors A' v = insert y (inNeighbors A v) := by
      ext u
      simp only [mem_inNeighbors, Finset.mem_insert, hiff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨hu, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hu
      · rintro (rfl | hu)
        · exact Or.inl ⟨rfl, hvx⟩
        · exact Or.inr ⟨hu, fun ⟨_, h⟩ => hvy h⟩
    have hnot : y ∉ inNeighbors A v := by
      rw [mem_inNeighbors, hvx]
      exact hA.not_symm hxy
    rw [hset, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one,
      if_pos hvx, if_neg hvy]
    linarith
  · by_cases hvy : v = y
    · have hset : inNeighbors A' v = (inNeighbors A v).erase x := by
        ext u
        simp only [mem_inNeighbors, Finset.mem_erase, hiff]
        constructor
        · rintro (⟨_, h⟩ | ⟨hu, hn⟩)
          · exact (hvx h).elim
          · exact ⟨fun hux => hn ⟨hux, hvy⟩, hu⟩
        · rintro ⟨hux, hu⟩
          exact Or.inr ⟨hu, fun ⟨h, _⟩ => hux h⟩
      have hmem : x ∈ inNeighbors A v := by
        rw [mem_inNeighbors, hvy]
        exact hxy
      have hcard : (inNeighbors A' v).card + 1 = (inNeighbors A v).card := by
        rw [hset, Finset.card_erase_add_one hmem]
      rw [← hcard, Nat.cast_add, Nat.cast_one, if_neg hvx, if_pos hvy]
      linarith
    · have hset : inNeighbors A' v = inNeighbors A v := by
        ext u
        simp only [mem_inNeighbors, hiff]
        constructor
        · rintro (⟨_, h⟩ | ⟨hu, _⟩)
          · exact (hvx h).elim
          · exact hu
        · intro hu
          exact Or.inr ⟨hu, fun ⟨_, h⟩ => hvy h⟩
      rw [hset, if_neg hvx, if_neg hvy]
      linarith

private theorem flipEdge_outdegree [DecidableEq V] {G : SimpleGraph V} {dir : Dir G} {x y : V}
    (hxy : dirArc G dir x y) (v : V) :
    (outdegree (dirArc G (flipEdge dir ⟨s(x, y), dirArc_mem_edgeSet hxy⟩)) v : ℤ) =
      (outdegree (dirArc G dir) v : ℤ) - (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  have hyx : dirArc G (revDir dir) y x := (dirArc_revDir_iff dir y x).mpr hxy
  have hind := flipEdge_indegree hyx v
  have hswap : (⟨s(y, x), dirArc_mem_edgeSet hyx⟩ : G.edgeSet) =
      ⟨s(x, y), dirArc_mem_edgeSet hxy⟩ := Subtype.ext Sym2.eq_swap
  rw [hswap, ← revDir_flipEdge, indegree_revDir, indegree_revDir] at hind
  linarith

def IsDirPath (A : V → V → Prop) : V → V → List V → Prop
  | _, _, [] => False
  | w, u, [x] => w = x ∧ u = x
  | w, u, x :: y :: vs => w = x ∧ A x y ∧ IsDirPath A y u (y :: vs)

theorem IsDirPath.mono_mem {A B : V → V → Prop} {w u : V} {l : List V}
    (h : IsDirPath A w u l) (hAB : ∀ a b, a ∈ l → b ∈ l → A a b → B a b) :
    IsDirPath B w u l := by
  induction l generalizing w with
  | nil => exact h.elim
  | cons x xs ih =>
    cases xs with
    | nil => exact h
    | cons y ys =>
      rcases h with ⟨hwx, hxy, htail⟩
      exact ⟨hwx, hAB x y (by simp) (by simp) hxy,
        ih htail fun a b ha hb => hAB a b (by simp [ha]) (by simp [hb])⟩

private theorem IsDirPath.drop_from {A : V → V → Prop} {x y u : V} {l : List V}
    (hp : IsDirPath A y u l) (hnd : l.Nodup) (hx : x ∈ l) :
    ∃ l' : List V, IsDirPath A x u l' ∧ l'.Nodup := by
  induction l generalizing y with
  | nil => exact hp.elim
  | cons a as ih =>
    rcases List.mem_cons.mp hx with hxa | hx'
    · cases as with
      | nil => exact ⟨[a], ⟨hxa, hp.2⟩, hnd⟩
      | cons b bs => exact ⟨a :: b :: bs, ⟨hxa, hp.2.1, hp.2.2⟩, hnd⟩
    · cases as with
      | nil => simp at hx'
      | cons b bs => exact ih hp.2.2 (List.nodup_cons.mp hnd).2 hx'

private theorem reflTransGen_head_ind {r : V → V → Prop} {P : V → Prop} {b : V}
    (hrefl : P b) (hhead : ∀ x y, r x y → P y → P x)
    {a : V} (h : Relation.ReflTransGen r a b) : P a := by
  have aux : ∀ {c : V}, Relation.ReflTransGen r a c → P c → P a := by
    intro c hac
    induction hac with
    | refl => exact fun ha => ha
    | tail _ hxy ih => exact fun hy => ih (hhead _ _ hxy hy)
  exact aux h hrefl

theorem exists_nodup_directed_path {A : V → V → Prop} {w u : V}
    (h : Relation.ReflTransGen A w u) :
    ∃ l : List V, IsDirPath A w u l ∧ l.Nodup := by
  refine reflTransGen_head_ind (b := u) (P := fun x => ∃ l : List V, IsDirPath A x u l ∧ l.Nodup)
    ⟨[u], ⟨rfl, rfl⟩, by simp⟩ ?_ h
  rintro a b hab ⟨l, hp, hnd⟩
  rcases Classical.em (a ∈ l) with ha | ha
  · exact hp.drop_from hnd ha
  · cases l with
    | nil => exact hp.elim
    | cons x xs =>
      have hbx : b = x := by cases xs <;> exact hp.1
      exact ⟨a :: x :: xs, ⟨rfl, hbx ▸ hab, hbx ▸ hp⟩, List.nodup_cons.mpr ⟨ha, hnd⟩⟩

theorem exists_flip_dirPath [DecidableEq V] {G : SimpleGraph V} {w u : V} {l : List V}
    {dir : Dir G} (hp : IsDirPath (dirArc G dir) w u l) (hnd : l.Nodup) :
    ∃ dir' : Dir G,
      (∀ v : V,
        (indegree (dirArc G dir') v : ℤ) =
          (indegree (dirArc G dir) v : ℤ) + (if v = w then 1 else 0) - (if v = u then 1 else 0)) ∧
      (∀ v : V,
        (outdegree (dirArc G dir') v : ℤ) =
          (outdegree (dirArc G dir) v : ℤ) - (if v = w then 1 else 0) + (if v = u then 1 else 0)) := by
  induction l generalizing w dir with
  | nil => exact hp.elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      rcases hp with ⟨hwx, hux⟩
      refine ⟨dir, fun v => ?_, fun v => ?_⟩ <;> rw [hwx, hux] <;> linarith
    | cons y ys =>
      rcases hp with ⟨hwx, hxy, htail⟩
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_tail⟩
      let dir₁ : Dir G := flipEdge dir ⟨s(x, y), dirArc_mem_edgeSet hxy⟩
      have htail₁ : IsDirPath (dirArc G dir₁) y u (y :: ys) := by
        refine htail.mono_mem fun a b ha _ hab => ?_
        have hax : a ≠ x := fun h => hx_not (h ▸ ha)
        exact (dirArc_flipEdge_iff hxy a b).mpr (Or.inr ⟨hab, fun ⟨h, _⟩ => hax h⟩)
      rcases ih htail₁ hnd_tail with ⟨dir', hind', hout'⟩
      refine ⟨dir', fun v => ?_, fun v => ?_⟩
      · have h1 := hind' v
        dsimp only [dir₁] at h1
        have h2 := flipEdge_indegree hxy v
        rw [hwx]
        linarith
      · have h1 := hout' v
        dsimp only [dir₁] at h1
        have h2 := flipEdge_outdegree hxy v
        rw [hwx]
        linarith

theorem path_reversal_lt_potential {G : SimpleGraph V} (dir : Dir G)
    {w u : V} {l : List V}
    (hp : IsDirPath (dirArc G dir) w u l) (hnd : l.Nodup)
    (hu : outdegree (dirArc G dir) u + 2 ≤ indegree (dirArc G dir) u)
    (hw : indegree (dirArc G dir) w + 1 ≤ outdegree (dirArc G dir) w) :
    ∃ dir' : Dir G,
      (∀ v : V, v ≠ u → v ≠ w →
        indegree (dirArc G dir') v = indegree (dirArc G dir) v ∧
        outdegree (dirArc G dir') v = outdegree (dirArc G dir) v) ∧
      (indegree (dirArc G dir') u = indegree (dirArc G dir) u - 1 ∧
        outdegree (dirArc G dir') u = outdegree (dirArc G dir) u + 1) ∧
      (indegree (dirArc G dir') w = indegree (dirArc G dir) w + 1 ∧
        outdegree (dirArc G dir') w = outdegree (dirArc G dir) w - 1) ∧
      potential G dir' < potential G dir := by
  classical
  rcases exists_flip_dirPath hp hnd with ⟨dir', hind, hout⟩
  set A := dirArc G dir
  set A' := dirArc G dir'
  have hwu : w ≠ u := by
    intro h
    rw [h] at hw
    omega
  have hu_in_z : (indegree A' u : ℤ) = (indegree A u : ℤ) - 1 := by
    have h := hind u
    rw [if_neg hwu.symm, if_pos rfl] at h
    linarith
  have hu_out_z : (outdegree A' u : ℤ) = (outdegree A u : ℤ) + 1 := by
    have h := hout u
    rw [if_neg hwu.symm, if_pos rfl] at h
    linarith
  have hw_in_z : (indegree A' w : ℤ) = (indegree A w : ℤ) + 1 := by
    have h := hind w
    rw [if_pos rfl, if_neg hwu] at h
    linarith
  have hw_out_z : (outdegree A' w : ℤ) = (outdegree A w : ℤ) - 1 := by
    have h := hout w
    rw [if_pos rfl, if_neg hwu] at h
    linarith
  have hother : ∀ v : V, v ≠ u → v ≠ w →
      indegree A' v = indegree A v ∧ outdegree A' v = outdegree A v := by
    intro v hvu hvw
    have hi := hind v
    have ho := hout v
    rw [if_neg hvw, if_neg hvu] at hi ho
    have hi' : (indegree A' v : ℤ) = indegree A v := by linarith
    have ho' : (outdegree A' v : ℤ) = outdegree A v := by linarith
    exact ⟨Nat.cast_inj.mp hi', Nat.cast_inj.mp ho'⟩
  have hu_in : indegree A' u = indegree A u - 1 := by
    have hpos : 1 ≤ indegree A u := by omega
    have h : (indegree A' u : ℤ) = ((indegree A u - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
      exact hu_in_z
    exact Nat.cast_inj.mp h
  have hu_out : outdegree A' u = outdegree A u + 1 := by
    have h : (outdegree A' u : ℤ) = ((outdegree A u + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact hu_out_z
    exact Nat.cast_inj.mp h
  have hw_in : indegree A' w = indegree A w + 1 := by
    have h : (indegree A' w : ℤ) = ((indegree A w + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact hw_in_z
    exact Nat.cast_inj.mp h
  have hw_out : outdegree A' w = outdegree A w - 1 := by
    have hpos : 1 ≤ outdegree A w := by omega
    have h : (outdegree A' w : ℤ) = ((outdegree A w - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
      exact hw_out_z
    exact Nat.cast_inj.mp h
  let f : Dir G → V → ℤ := fun d v =>
    (indegree (dirArc G d) v : ℤ) ^ 2 + (outdegree (dirArc G d) v : ℤ) ^ 2
  have hpot : ∀ d : Dir G, (potential G d : ℤ) = ∑ v : V, f d v := by
    intro d
    unfold potential
    have hcast : ∀ s : Finset V, ((∑ v ∈ s, ((indegree (dirArc G d) v) ^ 2 + (outdegree (dirArc G d) v) ^ 2) : ℕ) : ℤ) =
        ∑ v ∈ s, f d v := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]
      dsimp only [f]
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
    exact hcast Finset.univ
  have hsum_eq : ∑ v ∈ ({u, w} : Finset V), (f dir' v - f dir v) =
      ∑ v : V, (f dir' v - f dir v) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rcases hother v hv.1 hv.2 with ⟨hi, ho⟩
    change ((indegree A' v : ℤ) ^ 2 + (outdegree A' v : ℤ) ^ 2) -
      ((indegree A v : ℤ) ^ 2 + (outdegree A v : ℤ) ^ 2) = 0
    rw [hi, ho]
    ring
  have hpair : ∑ v ∈ ({u, w} : Finset V), (f dir' v - f dir v) =
      (f dir' u - f dir u) + (f dir' w - f dir w) :=
    Finset.sum_pair hwu.symm
  have hdiff_lt : (f dir' u - f dir u) + (f dir' w - f dir w) < 0 := by
    change (((indegree A' u : ℤ) ^ 2 + (outdegree A' u : ℤ) ^ 2) -
        ((indegree A u : ℤ) ^ 2 + (outdegree A u : ℤ) ^ 2)) +
      (((indegree A' w : ℤ) ^ 2 + (outdegree A' w : ℤ) ^ 2) -
        ((indegree A w : ℤ) ^ 2 + (outdegree A w : ℤ) ^ 2)) < 0
    rw [hu_in_z, hu_out_z, hw_in_z, hw_out_z]
    have hu' : ((outdegree A u + 2 : ℕ) : ℤ) ≤ indegree A u := Nat.cast_le.mpr hu
    have hw' : ((indegree A w + 1 : ℕ) : ℤ) ≤ outdegree A w := Nat.cast_le.mpr hw
    rw [Nat.cast_add, Nat.cast_ofNat] at hu'
    rw [Nat.cast_add, Nat.cast_one] at hw'
    set a : ℤ := (indegree A u : ℤ)
    set b : ℤ := (outdegree A u : ℤ)
    set c : ℤ := (indegree A w : ℤ)
    set d : ℤ := (outdegree A w : ℤ)
    have hid : ((a - 1) ^ 2 + (b + 1) ^ 2 - (a ^ 2 + b ^ 2)) +
        ((c + 1) ^ 2 + (d - 1) ^ 2 - (c ^ 2 + d ^ 2)) =
        -2 * (a - b - 1) - 2 * (d - c - 1) := by ring
    linarith
  have hplt : (potential G dir' : ℤ) < potential G dir := by
    rw [hpot dir', hpot dir]
    have hsub : ∑ v : V, (f dir' v - f dir v) = (∑ v : V, f dir' v) - ∑ v : V, f dir v := by
      rw [Finset.sum_sub_distrib]
    linarith
  exact ⟨dir', hother, ⟨hu_in, hu_out⟩, ⟨hw_in, hw_out⟩, Nat.cast_lt.mp hplt⟩

/-! ### Nearly-Balanced Orientation Theorem and corollaries -/

private theorem exists_min_nat {P : ℕ → Prop} (n : ℕ) :
    P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  refine Nat.strongRecOn (motive := fun n => P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k) n
    fun n ih hn => ?_
  rcases Classical.em (∃ k, k < n ∧ P k) with ⟨k, hkn, hk⟩ | h
  · exact ih k hkn hk
  · exact ⟨n, hn, fun k hkn hk => h ⟨k, hkn, hk⟩⟩

theorem exists_lower_potential_of_indeg_ge {G : SimpleGraph V} (dir : Dir G) {u : V}
    (hu : outdegree (dirArc G dir) u + 2 ≤ indegree (dirArc G dir) u) :
    ∃ dir' : Dir G, potential G dir' < potential G dir := by
  classical
  set A := dirArc G dir
  let R : Finset V := Finset.univ.filter (fun x => Relation.ReflTransGen A x u)
  have huR : u ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hno : ∀ x y, x ∉ R → y ∈ R → ¬ A x y := by
    intro x y hx hy hxy
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hx (Relation.ReflTransGen.head hxy hy)
  have hsum : ∑ v ∈ R, ((indegree A v : ℤ) - (outdegree A v : ℤ)) ≤ 0 :=
    sum_indegree_sub_outdegree_le_zero A R hno
  have hex : ∃ w ∈ R, indegree A w + 1 ≤ outdegree A w := by
    by_contra h
    have hrest : 0 ≤ ∑ v ∈ R.erase u, ((indegree A v : ℤ) - (outdegree A v : ℤ)) := by
      refine Finset.sum_nonneg fun v hv => ?_
      have hvR : v ∈ R := (Finset.mem_erase.mp hv).2
      have hv_ge : outdegree A v ≤ indegree A v := by
        by_contra hlt
        exact h ⟨v, hvR, by omega⟩
      have hv_ge' : (outdegree A v : ℤ) ≤ indegree A v := Nat.cast_le.mpr hv_ge
      linarith
    have hu' : ((outdegree A u + 2 : ℕ) : ℤ) ≤ indegree A u := Nat.cast_le.mpr hu
    rw [Nat.cast_add, Nat.cast_ofNat] at hu'
    have hsplit : ((indegree A u : ℤ) - (outdegree A u : ℤ)) +
        ∑ v ∈ R.erase u, ((indegree A v : ℤ) - (outdegree A v : ℤ)) =
        ∑ v ∈ R, ((indegree A v : ℤ) - (outdegree A v : ℤ)) :=
      Finset.add_sum_erase R (fun v => (indegree A v : ℤ) - (outdegree A v : ℤ)) huR
    linarith
  rcases hex with ⟨w, hwR, hw⟩
  have hreach : Relation.ReflTransGen A w u := by
    simpa only [R, Finset.mem_filter, Finset.mem_univ, true_and] using hwR
  rcases exists_nodup_directed_path hreach with ⟨l, hp, hnd⟩
  rcases path_reversal_lt_potential dir hp hnd hu hw with ⟨dir', -, -, -, hlt⟩
  exact ⟨dir', hlt⟩

theorem exists_balanced_orientation (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A : V → V → Prop, IsOrientation G A ∧
      ∀ v : V, G.degree v ≤ 2 * outdegree A v + 1 ∧ G.degree v ≤ 2 * indegree A v + 1 := by
  let dir₀ : Dir G := fun _ => false
  let P : ℕ → Prop := fun n => ∃ dir : Dir G, potential G dir = n
  have h0 : P (potential G dir₀) := ⟨dir₀, rfl⟩
  rcases exists_min_nat (potential G dir₀) h0 with ⟨_, ⟨dir, rfl⟩, hmin⟩
  refine ⟨dirArc G dir, dirArc_isOrientation G dir, fun v => ?_⟩
  have hdeg : outdegree (dirArc G dir) v + indegree (dirArc G dir) v = G.degree v :=
    outdegree_add_indegree_eq_degree (dirArc_isOrientation G dir) v
  have hin : ¬ outdegree (dirArc G dir) v + 2 ≤ indegree (dirArc G dir) v := by
    intro h
    rcases exists_lower_potential_of_indeg_ge dir h with ⟨dir', hlt⟩
    exact hmin (potential G dir') hlt ⟨dir', rfl⟩
  have hout : ¬ indegree (dirArc G dir) v + 2 ≤ outdegree (dirArc G dir) v := by
    intro h
    rw [← indegree_revDir dir v, ← outdegree_revDir dir v] at h
    rcases exists_lower_potential_of_indeg_ge (revDir dir) h with ⟨dir', hlt⟩
    rw [potential_revDir] at hlt
    exact hmin (potential G dir') hlt ⟨dir', rfl⟩
  omega

theorem exists_balanced_outdegree_ge_of_min_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (h : ∀ v : V, 2 * m ≤ G.degree v) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ ∀ v : V, m ≤ outdegree A v := by
  rcases exists_balanced_orientation G with ⟨A, hA, hbal⟩
  refine ⟨A, hA, fun v => ?_⟩
  have h1 := h v
  have h2 := (hbal v).1
  omega

theorem exists_balanced_outdegree_thomassen (G : SimpleGraph V) [DecidableRel G.Adj]
    (t d : ℕ) (h : ∀ v : V, 10 * t * d * (d + 1) ≤ G.degree v) :
    ∃ A : V → V → Prop, IsOrientation G A ∧
      ∀ v : V, 5 * t * d * (d + 1) ≤ (outNeighbors A v).card := by
  have h' : ∀ v : V, 2 * (5 * t * d * (d + 1)) ≤ G.degree v := by
    intro v
    have heq : 2 * (5 * t * d * (d + 1)) = 10 * t * d * (d + 1) := by ring
    rw [heq]
    exact h v
  rcases exists_balanced_outdegree_ge_of_min_degree G (5 * t * d * (d + 1)) h' with ⟨A, hA, hout⟩
  refine ⟨A, hA, fun v => ?_⟩
  rw [← outdegree_eq_card_outNeighbors]
  exact hout v

end Thomassen
