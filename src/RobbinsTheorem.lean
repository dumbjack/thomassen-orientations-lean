import Targets

namespace Thomassen

variable {V : Type*} [Fintype V]

/-- A finite graph is 2-edge-connected if it has at least two vertices and remains
connected after deleting any single edge. -/
def IsTwoEdgeConnected (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧ ∀ u v : V, u ≠ v → ∀ x y : V,
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ s(a, b) ≠ s(u, v)) x y

/-- A partial orientation directs a subset of edges of `G`, assigning at most one
direction to each edge. -/
def IsPartialOrientation (G : SimpleGraph V) (P : V → V → Prop) : Prop :=
  (∀ u v, P u v → G.Adj u v) ∧ (∀ u v, P u v → ¬ P v u)

/-- A directed relation `P` is strongly connected on `S` if every vertex in `S`
reaches every other vertex in `S` via `P`. -/
def IsStronglyConnectedOn (P : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen P u v

/-- A list whose consecutive entries are related by `R`. -/
def IsChainPath (R : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => R a b ∧ IsChainPath R (b :: t)

/-- Inductive invariant for ear decomposition: a nonempty subset `S` admitting a
partial orientation supported strictly inside `S` that is strongly connected on `S`. -/
def GoodSub (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∃ P : V → V → Prop,
    IsPartialOrientation G P ∧
    IsStronglyConnectedOn P S ∧
    ∀ a b, P a b → a ∈ S ∧ b ∈ S

/-! ### Elementary relation and list helpers -/

private theorem rtg_lift {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .tail ih (hf _ _ hbc)

private theorem exists_boundary_edge {R : V → V → Prop} {S : Finset V} {x y : V}
    (h : Relation.ReflTransGen R x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u w : V, u ∈ S ∧ w ∉ S ∧ R u w := by
  revert hy
  induction h with
  | refl =>
    intro hy
    exact absurd hx hy
  | tail _ hbc ih =>
    intro hc
    exact (fun {b c} (hbc : R b c) (hc : c ∉ S)
        (ih : b ∉ S → ∃ u w : V, u ∈ S ∧ w ∉ S ∧ R u w) => by
      by_cases hb : b ∈ S
      · exact ⟨b, c, hb, hc, hbc⟩
      · exact ih hb) hbc hc ih

private theorem isDirPath_of_append_left {R : V → V → Prop} {l₁ l₂ : List V}
    (h : IsChainPath R (l₁ ++ l₂)) : IsChainPath R l₁ := by
  induction l₁ with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' => exact ⟨h.1, ih h.2⟩

private theorem isDirPath_append_singleton {R : V → V → Prop} {l : List V} {b c : V}
    (h : IsChainPath R l) (hlast : l.getLast? = some b) (hbc : R b c) :
    IsChainPath R (l ++ [c]) := by
  induction l with
  | nil => cases hlast
  | cons a t ih =>
    cases t with
    | nil =>
      have hab : a = b := Option.some.inj hlast
      rw [hab]
      exact ⟨hbc, trivial⟩
    | cons d t' => exact ⟨h.1, ih h.2 hlast⟩

private theorem head?_append_eq {l₁ l₂ : List V} (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := by
  cases l₁ with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private theorem getLast?_append_singleton (l : List V) (c : V) :
    (l ++ [c]).getLast? = some c := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    cases t with
    | nil => rfl
    | cons _ _ => exact ih

private theorem nodup_append_singleton {l : List V} {c : V}
    (hl : l.Nodup) (hc : c ∉ l) : (l ++ [c]).Nodup := by
  induction l with
  | nil => exact List.nodup_singleton c
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    have hne : a ≠ c := fun h => hc (List.mem_cons.mpr (Or.inl h.symm))
    refine List.nodup_cons.mpr
      ⟨?_, ih ht (fun h => hc (List.mem_cons.mpr (Or.inr h)))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hat h
    · exact hne (List.mem_singleton.mp h)

private theorem nodup_of_append_left {l₁ l₂ : List V}
    (h : (l₁ ++ l₂).Nodup) : l₁.Nodup := by
  induction l₁ with
  | nil => exact List.nodup_nil
  | cons _ _ ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_append.mpr (Or.inl hm)), ih ht⟩

private theorem split_at_mem {l : List V} {c : V} (hc : c ∈ l) :
    ∃ l₁ l₂ : List V, l = l₁ ++ c :: l₂ := by
  induction l with
  | nil => cases hc
  | cons a t ih =>
    rcases List.mem_cons.mp hc with rfl | ht
    · exact ⟨[], t, rfl⟩
    · obtain ⟨l₁, l₂, rfl⟩ := ih ht
      exact ⟨a :: l₁, l₂, rfl⟩

private def HasArc : List V → V → V → Prop
  | [], _, _ => False
  | [_], _, _ => False
  | a :: b :: t, x, y => (a = x ∧ b = y) ∨ HasArc (b :: t) x y

private theorem hasArc_mem_left {l : List V} {x y : V} (h : HasArc l x y) : x ∈ l := by
  induction l with
  | nil => exact h.elim
  | cons _ t ih =>
    cases t with
    | nil => exact h.elim
    | cons _ _ =>
      rcases h with ⟨hax, _⟩ | h
      · exact List.mem_cons.mpr (Or.inl hax.symm)
      · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem hasArc_mem_right {l : List V} {x y : V} (h : HasArc l x y) : y ∈ l := by
  induction l with
  | nil => exact h.elim
  | cons _ t ih =>
    cases t with
    | nil => exact h.elim
    | cons _ _ =>
      rcases h with ⟨_, hby⟩ | h
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl hby.symm)))
      · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem hasArc_left_mem_dropLast {l : List V} {x y : V} (h : HasArc l x y) :
    x ∈ l.dropLast := by
  induction l with
  | nil => exact h.elim
  | cons _ t ih =>
    cases t with
    | nil => exact h.elim
    | cons _ _ =>
      rcases h with ⟨hax, _⟩ | h
      · rw [← hax]
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem hasArc_rel {R : V → V → Prop} {l : List V} {x y : V}
    (hp : IsChainPath R l) (ha : HasArc l x y) : R x y := by
  induction l with
  | nil => exact ha.elim
  | cons _ t ih =>
    cases t with
    | nil => exact ha.elim
    | cons _ _ =>
      rcases ha with ⟨rfl, rfl⟩ | ha
      · exact hp.1
      · exact ih hp.2 ha

private theorem hasArc_asymm {l : List V} {x y : V}
    (hnd : l.Nodup) (h1 : HasArc l x y) (h2 : HasArc l y x) : False := by
  induction l with
  | nil => exact h1.elim
  | cons _ t ih =>
    cases t with
    | nil => exact h1.elim
    | cons _ _ =>
      obtain ⟨ha_not, hbt_nd⟩ := List.nodup_cons.mp hnd
      rcases h1 with ⟨rfl, rfl⟩ | h1
      · rcases h2 with ⟨hab, _⟩ | h2
        · exact ha_not (List.mem_cons.mpr (Or.inl hab))
        · exact ha_not (hasArc_mem_right h2)
      · rcases h2 with ⟨rfl, rfl⟩ | h2
        · exact ha_not (hasArc_mem_right h1)
        · exact ih hbt_nd h1 h2

private theorem rtg_of_mem_from_head {Q : V → V → Prop} {h : V} {t : List V} {x : V}
    (hsub : ∀ a b, HasArc (h :: t) a b → Q a b) (hx : x ∈ h :: t) :
    Relation.ReflTransGen Q h x := by
  induction t generalizing h with
  | nil =>
    rw [List.mem_singleton.mp hx]
  | cons b _ ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact .refl
    · have hhb : Q h b := hsub h b (Or.inl ⟨rfl, rfl⟩)
      have hbx : Relation.ReflTransGen Q b x :=
        ih (fun a c hac => hsub a c (Or.inr hac)) hxt
      exact Relation.ReflTransGen.trans (.tail .refl hhb) hbx

private theorem rtg_of_mem_to_last {Q : V → V → Prop} {l : List V} {x z : V}
    (hsub : ∀ a b, HasArc l a b → Q a b) (hlast : l.getLast? = some z) (hx : x ∈ l) :
    Relation.ReflTransGen Q x z := by
  induction l generalizing x with
  | nil => cases hx
  | cons a t ih =>
    cases t with
    | nil =>
      have haz : a = z := Option.some.inj hlast
      have hxa : x = a := List.mem_singleton.mp hx
      rw [hxa, haz]
    | cons b _ =>
      rcases List.mem_cons.mp hx with hxa | hxt
      · rw [hxa]
        have hab : Q a b := hsub a b (Or.inl ⟨rfl, rfl⟩)
        have hbz : Relation.ReflTransGen Q b z :=
          ih (fun c d hcd => hsub c d (Or.inr hcd)) hlast (List.mem_cons.mpr (Or.inl rfl))
        exact Relation.ReflTransGen.trans (.tail .refl hab) hbz
      · exact ih (fun c d hcd => hsub c d (Or.inr hcd)) hlast hxt

private def listToFinset [DecidableEq V] : List V → Finset V
  | [] => ∅
  | a :: t => insert a (listToFinset t)

private theorem mem_listToFinset [DecidableEq V] (l : List V) (x : V) :
    x ∈ listToFinset l ↔ x ∈ l := by
  induction l with
  | nil => simp [listToFinset]
  | cons a t ih => simp only [listToFinset, Finset.mem_insert, List.mem_cons, ih]

private def idxOf [DecidableEq V] : List V → V → ℕ
  | [], _ => 0
  | a :: t, x => if x = a then 0 else idxOf t x + 1

private theorem idxOf_inj [DecidableEq V] {l : List V} {x y : V}
    (hx : x ∈ l) (hy : y ∈ l) (h : idxOf l x = idxOf l y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [idxOf] at h
    by_cases hxa : x = a <;> by_cases hya : y = a
    · exact hxa.trans hya.symm
    · rw [if_pos hxa, if_neg hya] at h
      omega
    · rw [if_neg hxa, if_pos hya] at h
      omega
    · rw [if_neg hxa, if_neg hya] at h
      exact ih ((List.mem_cons.mp hx).resolve_left hxa)
        ((List.mem_cons.mp hy).resolve_left hya) (by omega)

private theorem exists_surj_list (S : Finset V) : ∃ l : List V, ∀ x ∈ S, x ∈ l := by
  classical
  refine Finset.induction_on S ⟨[], fun _ h => by simp at h⟩ ?_
  intro a _ _ ⟨l, hl⟩
  refine ⟨a :: l, fun x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with hxa | hxs
  · exact List.mem_cons.mpr (Or.inl hxa)
  · exact List.mem_cons.mpr (Or.inr (hl x hxs))

/-! ### Connectivity, simple chains, and ear extraction -/

theorem twoEdgeConnected_of_twoVertexConnected (G : SimpleGraph V)
    (hG : IsVertexKConnected G 2) : IsTwoEdgeConnected G := by
  classical
  obtain ⟨hcard, hreach⟩ := hG
  refine ⟨by omega, ?_⟩
  intro u v huv x y
  have avoid : ∀ z : V, (z = u ∨ z = v) → ∀ a b : V, a ≠ z → b ≠ z →
      Relation.ReflTransGen (fun p q => G.Adj p q ∧ s(p, q) ≠ s(u, v)) a b := by
    intro z hz a b ha hb
    have hS : ({z} : Finset V).card < 2 := by
      rw [Finset.card_singleton]
      omega
    have ha' : a ∉ ({z} : Finset V) := fun h => ha (Finset.mem_singleton.mp h)
    have hb' : b ∉ ({z} : Finset V) := fun h => hb (Finset.mem_singleton.mp h)
    refine rtg_lift Subtype.val ?_ (hreach {z} hS ⟨a, ha'⟩ ⟨b, hb'⟩)
    intro p q hpq
    refine ⟨hpq, fun heq => ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases hz with rfl | rfl
      · exact p.2 (Finset.mem_singleton.mpr hp)
      · exact q.2 (Finset.mem_singleton.mpr hq)
    · rcases hz with rfl | rfl
      · exact q.2 (Finset.mem_singleton.mpr hq)
      · exact p.2 (Finset.mem_singleton.mpr hp)
  have exists_third : ∃ z : V, z ≠ u ∧ z ≠ v := by
    have htwo : ({u, v} : Finset V).card ≤ 2 := by
      have h1 : ({u, v} : Finset V).card ≤ ({v} : Finset V).card + 1 :=
        Finset.card_insert_le u {v}
      rw [Finset.card_singleton] at h1
      exact h1
    by_contra hall
    have huniv : Finset.univ ⊆ ({u, v} : Finset V) := by
      intro z _
      by_contra hz
      have hzu : z ≠ u := fun h => hz (Finset.mem_insert.mpr (Or.inl h))
      have hzv : z ≠ v := fun h =>
        hz (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      exact hall ⟨z, hzu, hzv⟩
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ] at hle
    omega
  by_cases hxu : x = u
  · by_cases hyu : y = u
    · rw [hxu, hyu]
    · by_cases hyv : y = v
      · obtain ⟨z, hzu, hzv⟩ := exists_third
        rw [hxu, hyv]
        exact (avoid v (Or.inr rfl) u z huv hzv).trans (avoid u (Or.inl rfl) z v hzu huv.symm)
      · rw [hxu]
        exact avoid v (Or.inr rfl) u y huv hyv
  · by_cases hyu : y = u
    · by_cases hxv : x = v
      · obtain ⟨z, hzu, hzv⟩ := exists_third
        rw [hxv, hyu]
        exact (avoid u (Or.inl rfl) v z huv.symm hzu).trans (avoid v (Or.inr rfl) z u hzv huv)
      · rw [hyu]
        exact avoid v (Or.inr rfl) x u hxv huv
    · exact avoid u (Or.inl rfl) x y hxu hyu

private theorem simple_chain_extend {R : V → V → Prop} {x b c : V}
    (ih : ∃ l : List V, l.Nodup ∧ l.head? = some x ∧ l.getLast? = some b ∧ IsChainPath R l)
    (hbc : R b c) :
    ∃ l : List V, l.Nodup ∧ l.head? = some x ∧ l.getLast? = some c ∧ IsChainPath R l := by
  obtain ⟨l, hnd, hhead, hlast, hpath⟩ := ih
  by_cases hc : c ∈ l
  · obtain ⟨l₁, l₂, hl_eq⟩ := split_at_mem hc
    have hl_eq' : l = (l₁ ++ [c]) ++ l₂ := by
      rw [hl_eq, List.append_assoc]
      rfl
    rw [hl_eq'] at hnd hhead hpath
    have hne : l₁ ++ [c] ≠ [] := by cases l₁ <;> intro h <;> cases h
    exact ⟨l₁ ++ [c], nodup_of_append_left hnd, (head?_append_eq hne).symm.trans hhead,
      getLast?_append_singleton l₁ c, isDirPath_of_append_left hpath⟩
  · have hne : l ≠ [] := fun h => by rw [h] at hhead; cases hhead
    exact ⟨l ++ [c], nodup_append_singleton hnd hc, (head?_append_eq hne).trans hhead,
      getLast?_append_singleton l c, isDirPath_append_singleton hpath hlast hbc⟩

theorem exists_simple_chain {R : V → V → Prop} {x y : V}
    (h : Relation.ReflTransGen R x y) :
    ∃ l : List V, l.Nodup ∧ l.head? = some x ∧ l.getLast? = some y ∧ IsChainPath R l := by
  induction h with
  | refl => exact ⟨[x], List.nodup_singleton x, rfl, rfl, trivial⟩
  | tail _ hbc ih => exact simple_chain_extend ih hbc

theorem exists_ear_to_set {R : V → V → Prop} (S : Finset V) {w u : V} {rest : List V}
    (hnodup : (w :: rest).Nodup)
    (hpath : IsChainPath R (w :: rest))
    (hw : w ∉ S)
    (hu : u ∈ S)
    (hlast : (w :: rest).getLast? = some u) :
    ∃ (p_tail : List V) (u' : V),
      u' ∈ S ∧
      (w :: p_tail).Nodup ∧
      IsChainPath R (w :: p_tail) ∧
      (w :: p_tail).getLast? = some u' ∧
      (∀ x ∈ (w :: p_tail).dropLast, x ∉ S) ∧
      (∀ x ∈ w :: p_tail, x ∈ w :: rest) := by
  induction rest generalizing w with
  | nil =>
    have hwu : w = u := Option.some.inj hlast
    rw [hwu] at hw
    exact absurd hu hw
  | cons b _ ih =>
    obtain ⟨hw_not, hbt_nd⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hwb, hbt_path⟩ := hpath
    by_cases hb : b ∈ S
    · refine ⟨[b], b, hb, ?_, ⟨hwb, trivial⟩, rfl, ?_, ?_⟩
      · have hwb_not : w ∉ [b] := fun h =>
          hw_not (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
        exact List.nodup_cons.mpr ⟨hwb_not, List.nodup_singleton b⟩
      · intro x hx
        rw [List.mem_singleton.mp hx]
        exact hw
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx))))
    · obtain ⟨p_tail', u', hu', hp_nd', hp_path', hp_last', hp_out', hp_sub'⟩ :=
        ih hbt_nd hbt_path hb hlast
      refine ⟨b :: p_tail', u', hu', ?_, ⟨hwb, hp_path'⟩, hp_last', ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun h => hw_not (hp_sub' w h), hp_nd'⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hw
        · exact hp_out' x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (hp_sub' x hx))

/-! ### Ear extension and Robbins' theorem -/

private theorem exists_strict_goodSub_ext (G : SimpleGraph V) (hG : IsTwoEdgeConnected G)
    (S : Finset V) (hgood : GoodSub G S) (hv : ∃ v : V, v ∉ S) :
    ∃ S' : Finset V, S.card < S'.card ∧ GoodSub G S' := by
  classical
  obtain ⟨⟨s₀, hs₀⟩, P, hP, hP_sc, hP_supp⟩ := hgood
  obtain ⟨t₀, ht₀⟩ := hv
  have hst : s₀ ≠ t₀ := fun h => ht₀ (by rw [← h]; exact hs₀)
  obtain ⟨u, w, hu, hw, huw_adj, _⟩ :=
    exists_boundary_edge (hG.2 s₀ t₀ hst s₀ t₀) hs₀ ht₀
  have huw_ne : u ≠ w := fun h => hw (by rw [← h]; exact hu)
  obtain ⟨l, hl_nd, hl_head, hl_last, hl_path⟩ :=
    exists_simple_chain (hG.2 u w huw_ne w u)
  cases l with
  | nil => cases hl_head
  | cons w' rest =>
    have hww' : w' = w := Option.some.inj hl_head
    rw [hww'] at hl_nd hl_last hl_path
    obtain ⟨p_tail, u', hu', hp_nd, hp_path, hp_last, hp_out, _⟩ :=
      exists_ear_to_set S hl_nd hl_path hw hu hl_last
    let p : List V := w :: p_tail
    let S' : Finset V := S ∪ listToFinset p
    let P' : V → V → Prop := fun a b => P a b ∨ (u = a ∧ w = b) ∨ HasArc p a b
    have hP'_adj : ∀ a b, P' a b → G.Adj a b := by
      intro a b hab
      rcases hab with h | ⟨rfl, rfl⟩ | h
      · exact hP.1 a b h
      · exact huw_adj
      · exact (hasArc_rel hp_path h).1
    have hnew_not_in_S : ∀ a b, (u = a ∧ w = b) ∨ HasArc p a b → ¬ (a ∈ S ∧ b ∈ S) := by
      intro a b hab ⟨ha, hb⟩
      rcases hab with ⟨rfl, rfl⟩ | h
      · exact hw hb
      · exact hp_out a (hasArc_left_mem_dropLast h) ha
    have hP'_asymm : ∀ a b, P' a b → ¬ P' b a := by
      intro a b hab hba
      rcases hab with h1 | h1
      · rcases hba with h2 | h2
        · exact hP.2 a b h1 h2
        · obtain ⟨ha, hb⟩ := hP_supp a b h1
          exact hnew_not_in_S b a h2 ⟨hb, ha⟩
      · rcases hba with h2 | h2
        · obtain ⟨hb, ha⟩ := hP_supp b a h2
          exact hnew_not_in_S a b h1 ⟨ha, hb⟩
        · rcases h1 with ⟨rfl, rfl⟩ | h1
          · rcases h2 with ⟨huw', _⟩ | h2
            · exact huw_ne huw'
            · exact (hasArc_rel hp_path h2).2 Sym2.eq_swap
          · rcases h2 with ⟨rfl, rfl⟩ | h2
            · exact (hasArc_rel hp_path h1).2 Sym2.eq_swap
            · exact hasArc_asymm hp_nd h1 h2
    have hP'_sc : IsStronglyConnectedOn P' S' := by
      have hP_sub : ∀ a b, Relation.ReflTransGen P a b → Relation.ReflTransGen P' a b :=
        fun _ _ h => by induction h with | refl => exact .refl | tail _ hxy ih => exact .tail ih (Or.inl hxy)
      have hP_arc : ∀ a b, HasArc p a b → P' a b := fun _ _ h => Or.inr (Or.inr h)
      have huw_rtg : Relation.ReflTransGen P' u w := .tail .refl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      intro a ha b hb
      have ha_u : Relation.ReflTransGen P' a u := by
        rcases Finset.mem_union.mp ha with haS | hap
        · exact hP_sub a u (hP_sc a haS u hu)
        · have hap' : a ∈ p := (mem_listToFinset p a).mp hap
          exact (rtg_of_mem_to_last hP_arc hp_last hap').trans (hP_sub u' u (hP_sc u' hu' u hu))
      have hu_b : Relation.ReflTransGen P' u b := by
        rcases Finset.mem_union.mp hb with hbS | hbp
        · exact hP_sub u b (hP_sc u hu b hbS)
        · have hbp' : b ∈ w :: p_tail := (mem_listToFinset p b).mp hbp
          exact huw_rtg.trans (rtg_of_mem_from_head hP_arc hbp')
      exact ha_u.trans hu_b
    have hP'_supp : ∀ a b, P' a b → a ∈ S' ∧ b ∈ S' := by
      intro a b hab
      rcases hab with h | ⟨hua, hwb⟩ | h
      · obtain ⟨ha, hb⟩ := hP_supp a b h
        exact ⟨Finset.mem_union.mpr (Or.inl ha), Finset.mem_union.mpr (Or.inl hb)⟩
      · rw [← hua, ← hwb]
        have hwp : w ∈ listToFinset p :=
          (mem_listToFinset p w).mpr (List.mem_cons.mpr (Or.inl rfl))
        exact ⟨Finset.mem_union.mpr (Or.inl hu), Finset.mem_union.mpr (Or.inr hwp)⟩
      · have hap : a ∈ listToFinset p := (mem_listToFinset p a).mpr (hasArc_mem_left h)
        have hbp : b ∈ listToFinset p := (mem_listToFinset p b).mpr (hasArc_mem_right h)
        exact ⟨Finset.mem_union.mpr (Or.inr hap), Finset.mem_union.mpr (Or.inr hbp)⟩
    have hcard : S.card < S'.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro x hx
        exact Finset.mem_union.mpr (Or.inl hx)
      · intro heq
        apply hw
        rw [heq]
        exact Finset.mem_union.mpr
          (Or.inr ((mem_listToFinset p w).mpr (List.mem_cons.mpr (Or.inl rfl))))
    exact ⟨S', hcard, ⟨⟨u, Finset.mem_union.mpr (Or.inl hu)⟩, P', ⟨hP'_adj, hP'_asymm⟩,
      hP'_sc, hP'_supp⟩⟩

private theorem goodSub_univ_of_gap (G : SimpleGraph V) (hG : IsTwoEdgeConnected G) :
    ∀ n : ℕ, ∀ S : Finset V, Fintype.card V - S.card ≤ n → GoodSub G S →
      GoodSub G Finset.univ
  | 0, S, hgap, hgood => by
    have huniv : S = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      by_contra hx
      have hss : S ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ S, fun h => hx (by rw [h]; exact Finset.mem_univ x)⟩
      have hlt : S.card < Fintype.card V := by
        have := Finset.card_lt_card hss
        rwa [Finset.card_univ] at this
      omega
    rwa [huniv] at hgood
  | n + 1, S, hgap, hgood => by
    by_cases hall : ∀ x : V, x ∈ S
    · have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rwa [huniv] at hgood
    · have hv : ∃ v : V, v ∉ S := by
        by_contra hnone
        exact hall fun x => by
          by_contra hx
          exact hnone ⟨x, hx⟩
      obtain ⟨S', hlt, hgood'⟩ := exists_strict_goodSub_ext G hG S hgood hv
      have hle : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
      exact goodSub_univ_of_gap G hG n S' (by omega) hgood'

theorem exists_spanning_strong_partial_orientation (G : SimpleGraph V)
    (hG : IsTwoEdgeConnected G) :
    ∃ P : V → V → Prop, IsPartialOrientation G P ∧ IsStronglyConnectedOn P Finset.univ := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.1; omega)
  obtain ⟨v₀⟩ := hne
  have hbase : GoodSub G {v₀} := by
    refine ⟨⟨v₀, Finset.mem_singleton_self v₀⟩, fun _ _ => False,
      ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩, ?_, fun _ _ h => h.elim⟩
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
  obtain ⟨_, P, hP, hsc, _⟩ :=
    goodSub_univ_of_gap G hG (Fintype.card V) {v₀} (Nat.sub_le _ _) hbase
  exact ⟨P, hP, hsc⟩

theorem complete_partial_orientation (G : SimpleGraph V) (P : V → V → Prop)
    (hP : IsPartialOrientation G P) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ ∀ u v, P u v → A u v := by
  classical
  obtain ⟨l, hl⟩ := exists_surj_list (Finset.univ : Finset V)
  refine ⟨fun u v => P u v ∨ (G.Adj u v ∧ ¬ P u v ∧ ¬ P v u ∧ idxOf l u < idxOf l v),
    ⟨?_, ?_⟩, fun _ _ h => Or.inl h⟩
  · intro u v h
    rcases h with h | ⟨hadj, _⟩
    · exact hP.1 u v h
    · exact hadj
  · intro u v hadj
    by_cases hp1 : P u v
    · left
      refine ⟨Or.inl hp1, fun h => ?_⟩
      rcases h with hp2 | ⟨_, _, hnp1, _⟩
      · exact hP.2 u v hp1 hp2
      · exact hnp1 hp1
    · by_cases hp2 : P v u
      · right
        refine ⟨Or.inl hp2, fun h => ?_⟩
        rcases h with hp1' | ⟨_, _, hnp2, _⟩
        · exact hp1 hp1'
        · exact hnp2 hp2
      · have hne : u ≠ v := G.ne_of_adj hadj
        have hidx : idxOf l u ≠ idxOf l v :=
          fun h => hne (idxOf_inj (hl u (Finset.mem_univ u)) (hl v (Finset.mem_univ v)) h)
        by_cases hlt : idxOf l u < idxOf l v
        · left
          refine ⟨Or.inr ⟨hadj, hp1, hp2, hlt⟩, fun h => ?_⟩
          rcases h with h | ⟨_, _, _, hgt⟩
          · exact hp2 h
          · omega
        · right
          have hgt : idxOf l v < idxOf l u := by omega
          refine ⟨Or.inr ⟨(G.adj_comm _ _).mp hadj, hp2, hp1, hgt⟩, fun h => ?_⟩
          rcases h with h | ⟨_, _, _, hlt'⟩
          · exact hp1 h
          · omega

/-- Robbins' theorem: every 2-edge-connected finite graph admits a strongly connected
orientation. -/
theorem robbins_theorem (G : SimpleGraph V) (hG : IsTwoEdgeConnected G) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ IsVertexKStronglyConnected A 1 := by
  obtain ⟨P, hP, hsc⟩ := exists_spanning_strong_partial_orientation G hG
  obtain ⟨A, hA, hPA⟩ := complete_partial_orientation G P hP
  refine ⟨A, hA, ⟨by have := hG.1; omega, ?_⟩⟩
  intro S hS u v
  have hS_empty : ∀ x : V, x ∉ S := by
    intro x hx
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  have huv_A : Relation.ReflTransGen A u.1 v.1 :=
    rtg_lift id hPA (hsc u.1 (Finset.mem_univ _) v.1 (Finset.mem_univ _))
  exact rtg_lift (fun x => (⟨x, hS_empty x⟩ : {w : V // w ∉ S})) (fun _ _ h => h) huv_A

theorem robbins_of_twoVertexConnected (G : SimpleGraph V) (hG : IsVertexKConnected G 2) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ IsVertexKStronglyConnected A 1 :=
  robbins_theorem G (twoEdgeConnected_of_twoVertexConnected G hG)

/-- Reduction of `Theorem1_2` for all `k` to sparse packings with `d ≥ 4`, handling
`k = 1` via Robbins' theorem. -/
theorem thomassen_of_packing_ge_four (G : SimpleGraph V)
    (hp : ∀ d : ℕ, 4 ≤ d → IsVertexKConnected G (20 * d * (d + 1)) → SparsePacking G d)
    (k : ℕ) : Theorem1_2 G k := by
  classical
  intro hk hG
  by_cases hk2 : 2 ≤ k
  · exact thomassen_ge_two_of_packing G k hk2 hG (hp (4 * k - 4) (by omega))
  · have hk1 : k = 1 := by omega
    subst hk1
    exact robbins_of_twoVertexConnected G (conn_mono G (by decide : 2 ≤ 320 * 1 ^ 2) hG)

end Thomassen
