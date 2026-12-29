import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The Radon number of a finite convex geometry is at most twice its Helly number -/

namespace RadonGeometry

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A convex geometry on the ground set `E`, given by its family `K` of convex sets. -/
structure IsGeometry (E : Finset α) (K : Finset (Finset α)) : Prop where
  empty_mem : ∅ ∈ K
  ground_mem : E ∈ K
  subset_ground : ∀ C ∈ K, C ⊆ E
  inter_mem : ∀ C ∈ K, ∀ D ∈ K, C ∩ D ∈ K
  extend : ∀ C ∈ K, C ≠ E → ∃ x ∈ E, x ∉ C ∧ insert x C ∈ K

/-- A free set: all of its subsets are convex. -/
def Free (K : Finset (Finset α)) (F : Finset α) : Prop := ∀ G ⊆ F, G ∈ K

/-- The convex hull. -/
def hull (K : Finset (Finset α)) (A : Finset α) : Finset α :=
  univ.filter fun x => ∀ C ∈ K, A ⊆ C → x ∈ C

/-- Augmented chains over `ZMod 2`. -/
abbrev Chain (α : Type*) := Finset α → ZMod 2

/-- The boundary. -/
def bd (c : Chain α) : Chain α := fun s => ∑ x ∈ univ \ s, c (insert x s)

lemma two_zero (a : ZMod 2) : a + a = 0 := by
  revert a; decide

lemma bd_add (c d : Chain α) : bd (c + d) = bd c + bd d := by
  funext s; simp [bd, sum_add_distrib]

lemma bd_zero : bd (0 : Chain α) = 0 := by
  funext s; simp [bd]

lemma bd_bd (c : Chain α) : bd (bd c) = 0 := by
  funext s
  simp only [bd, Pi.zero_apply]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.insert_comm]
    exact two_zero _
  · rintro ⟨x, y⟩ hp _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hp
    exact hp.2.1 h.1
  · rintro ⟨x, y⟩ hp
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · intro p _; rfl

/-- `c` lives on the free sets contained in `C`. -/
def Supp (K : Finset (Finset α)) (C : Finset α) (c : Chain α) : Prop :=
  ∀ s, c s ≠ 0 → s ⊆ C ∧ Free K s

/-- Every cycle on the free complex of `K` inside `C` bounds. -/
def Acyclic (K : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ z, Supp K C z → bd z = 0 → ∃ d, Supp K C d ∧ bd d = z

/-- Restriction of a geometry to a convex set. -/
lemma restrict {E : Finset α} {K : Finset (Finset α)} (h : IsGeometry E K) {C : Finset α}
    (hC : C ∈ K) : IsGeometry C (K.filter (· ⊆ C)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h.empty_mem]
  · simp [hC]
  · intro D hD; exact (mem_filter.1 hD).2
  · intro D hD D' hD'
    rw [mem_filter] at hD hD' ⊢
    exact ⟨h.inter_mem _ hD.1 _ hD'.1, inter_subset_left.trans hD.2⟩
  · intro D hD hne
    rw [mem_filter] at hD
    have key : ∀ n, ∀ M ∈ K, M ∩ C = D → (E \ M).card = n →
        ∃ x ∈ C, x ∉ D ∧ insert x D ∈ K := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M hM hMC hn
        have hME : M ≠ E := by
          rintro rfl
          rw [inter_eq_right.2 (h.subset_ground C hC)] at hMC
          exact hne hMC.symm
        obtain ⟨x, hxE, hxM, hx⟩ := h.extend M hM hME
        by_cases hxC : x ∈ C
        · refine ⟨x, hxC, ?_, ?_⟩
          · intro hxD; rw [← hMC] at hxD; exact hxM (mem_inter.1 hxD).1
          · have e : insert x M ∩ C = insert x D := by
              rw [insert_inter_of_mem hxC, hMC]
            rw [← e]; exact h.inter_mem _ hx _ hC
        · refine ih _ ?_ (insert x M) hx ?_ rfl
          · subst hn
            apply card_lt_card
            refine ⟨sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _), fun hs => ?_⟩
            have := hs (mem_sdiff.2 ⟨hxE, hxM⟩)
            simp at this
          · rw [insert_inter_of_notMem hxC, hMC]
    obtain ⟨x, hxC, hxD, hx⟩ := key _ D hD.1 (inter_eq_left.2 hD.2) rfl
    exact ⟨x, hxC, hxD, mem_filter.2 ⟨hx, insert_subset hxC hD.2⟩⟩

/-- Some point can be deleted. -/
lemma exists_extreme {E : Finset α} {K : Finset (Finset α)} (h : IsGeometry E K)
    (hE : E.Nonempty) : ∃ x ∈ E, E.erase x ∈ K := by
  have hne : (K.filter (· ≠ E)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨h.empty_mem, hE.ne_empty.symm⟩⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image _ card hne
  rw [mem_filter] at hM
  obtain ⟨x, hxE, hxM, hx⟩ := h.extend M hM.1 hM.2
  have : insert x M = E := by
    by_contra hc
    have := hmax _ (mem_filter.2 ⟨hx, hc⟩)
    rw [card_insert_of_notMem hxM] at this
    omega
  refine ⟨x, hxE, ?_⟩
  rw [← this, erase_insert hxM]; exact hM.1

/-- Contraction at a convex point. -/
lemma contract {E : Finset α} {K : Finset (Finset α)} (h : IsGeometry E K) {x : α}
    (hxE : x ∈ E) (hx : {x} ∈ K) :
    IsGeometry (E.erase x) ((K.filter (x ∈ ·)).image (·.erase x)) := by
  have mem : ∀ D, D ∈ (K.filter (x ∈ ·)).image (·.erase x) ↔ x ∉ D ∧ insert x D ∈ K := by
    intro D
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨M, ⟨hM, hxM⟩, rfl⟩
      exact ⟨notMem_erase _ _, by rwa [insert_erase hxM]⟩
    · rintro ⟨hxD, hD⟩
      exact ⟨insert x D, ⟨hD, mem_insert_self _ _⟩, erase_insert hxD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem]; simpa using hx
  · rw [mem]; exact ⟨notMem_erase _ _, by rw [insert_erase hxE]; exact h.ground_mem⟩
  · intro D hD
    rw [mem] at hD
    intro y hy
    refine mem_erase.2 ⟨fun e => hD.1 (e ▸ hy), ?_⟩
    exact h.subset_ground _ hD.2 (mem_insert_of_mem hy)
  · intro D hD D' hD'
    rw [mem] at hD hD' ⊢
    refine ⟨fun hc => hD.1 (mem_inter.1 hc).1, ?_⟩
    rw [insert_inter_distrib]; exact h.inter_mem _ hD.2 _ hD'.2
  · intro D hD hne
    rw [mem] at hD
    have hne' : insert x D ≠ E := by
      intro e; apply hne; rw [← e, erase_insert hD.1]
    obtain ⟨y, hyE, hyD, hy⟩ := h.extend _ hD.2 hne'
    rw [mem_insert, not_or] at hyD
    refine ⟨y, mem_erase.2 ⟨hyD.1, hyE⟩, hyD.2, ?_⟩
    rw [mem, Finset.insert_comm]
    refine ⟨?_, hy⟩
    rw [mem_insert, not_or]; exact ⟨Ne.symm hyD.1, hD.1⟩

/-- The cone from `x`. -/
def cone (x : α) (u : Chain α) : Chain α := fun s => if x ∈ s then u (s.erase x) else 0

lemma bd_cone (x : α) (u : Chain α) (hu : ∀ s, x ∈ s → u s = 0) :
    bd (cone x u) = u + cone x (bd u) := by
  funext s
  by_cases hx : x ∈ s
  · simp only [Pi.add_apply, cone, if_pos hx, bd, hu s hx, zero_add]
    have e : univ \ s.erase x = insert x (univ \ s) := by
      ext y; by_cases hy : y = x <;> simp [hy]
    rw [e, sum_insert (by simp [hx]), insert_erase hx, hu s hx, zero_add]
    refine sum_congr rfl fun y hy => ?_
    have hyx : y ≠ x := by
      rintro rfl; exact (mem_sdiff.1 hy).2 hx
    rw [if_pos (mem_insert_of_mem hx), erase_insert_of_ne hyx]
  · simp only [Pi.add_apply, cone, if_neg hx, add_zero, bd]
    rw [sum_eq_single x]
    · rw [if_pos (mem_insert_self _ _), erase_insert hx]
    · intro y _ hy
      rw [if_neg]
      rw [mem_insert, not_or]; exact ⟨Ne.symm hy, hx⟩
    · intro h; exact absurd (mem_sdiff.2 ⟨mem_univ _, hx⟩) h

/-- The free complex of a convex geometry on a nonempty ground set is acyclic. -/
theorem acyclic {E : Finset α} {K : Finset (Finset α)} (h : IsGeometry E K)
    (hE : E.Nonempty) : Acyclic K E := by
  induction hn : E.card using Nat.strong_induction_on generalizing E K with
  | _ n ih =>
    intro z hz hbz
    obtain ⟨x, hxE, hx⟩ := exists_extreme h hE
    by_cases h1 : E.erase x = ∅
    · -- one point: a cone over the empty set
      have hE1 : E = {x} := by
        rw [← insert_erase hxE, h1]; rfl
      have hsub : ∀ G, G ⊆ {x} → G ∈ K := by
        intro G hG
        rcases subset_singleton_iff.1 hG with rfl | rfl
        · exact h.empty_mem
        · rw [← hE1]; exact h.ground_mem
      set z0 : Chain α := fun s => if x ∈ s then 0 else z s with hz0
      refine ⟨cone x z0, ?_, ?_⟩
      · intro s hs
        simp only [cone] at hs
        split_ifs at hs with hxs
        · have := hz0 ▸ hs
          simp only [notMem_erase, if_false] at this
          have h2 := (hz _ this).1
          have h3 : s ⊆ E := by
            rw [← insert_erase hxs]
            exact insert_subset hxE h2
          exact ⟨h3, fun G hG => hsub G (hG.trans (hE1 ▸ h3))⟩
        · exact absurd rfl hs
      · have hzs : ∀ s, z s ≠ 0 → s = ∅ ∨ s = {x} := fun s hs =>
          subset_singleton_iff.1 (hE1 ▸ (hz s hs).1)
        have h0 : bd z0 = 0 := by
          funext s
          refine sum_eq_zero fun y _ => ?_
          simp only [hz0]
          split_ifs with hxs
          · rfl
          · by_contra hc
            rcases hzs _ hc with e | e
            · exact insert_ne_empty _ _ e
            · exact hxs (e ▸ mem_singleton_self x)
        rw [bd_cone x z0 (fun s hs => by simp [hz0, hs]), h0]
        have hc0 : cone x (0 : Chain α) = 0 := by
          funext s; simp [cone]
        rw [hc0, add_zero]
        funext s
        simp only [hz0]
        split_ifs with hxs
        · by_cases hs : s = {x}
          · have := congrFun hbz ∅
            simp only [bd, sdiff_empty, Pi.zero_apply] at this
            rw [sum_eq_single x] at this
            · rw [hs]; exact this.symm
            · intro y _ hy
              by_contra hc
              rcases hzs _ hc with e | e
              · exact insert_ne_empty _ _ e
              · apply hy
                have : y ∈ ({x} : Finset α) := e ▸ mem_insert_self y ∅
                exact mem_singleton.1 this
            · intro hc; exact absurd (mem_univ _) hc
          · by_contra hc
            rcases hzs s (Ne.symm hc) with e | e
            · rw [e] at hxs; exact notMem_empty _ hxs
            · exact hs e
        · rfl
    · have hE' : (E.erase x).Nonempty := nonempty_iff_ne_empty.2 h1
      have hlt : (E.erase x).card < n := hn ▸ card_erase_lt_of_mem hxE
      have acR : Acyclic (K.filter (· ⊆ E.erase x)) (E.erase x) :=
        ih _ hlt (restrict h hx) hE' rfl
      have freeR : ∀ s, s ⊆ E.erase x → (Free (K.filter (· ⊆ E.erase x)) s ↔ Free K s) := by
        intro s hs
        constructor
        · intro hf G hG; exact (mem_filter.1 (hf G hG)).1
        · intro hf G hG; exact mem_filter.2 ⟨hf G hG, hG.trans hs⟩
      have suppR : ∀ d : Chain α, Supp (K.filter (· ⊆ E.erase x)) (E.erase x) d → Supp K E d := by
        intro d hd s hs
        obtain ⟨h2, h3⟩ := hd s hs
        exact ⟨h2.trans (erase_subset _ _), (freeR s h2).1 h3⟩
      set z0 : Chain α := fun s => if x ∈ s then 0 else z s with hz0
      set w : Chain α := fun s => if x ∈ s then 0 else z (insert x s) with hw
      have hz0v : ∀ s, x ∈ s → z0 s = 0 := fun s hs => by simp [hz0, hs]
      have hwv : ∀ s, x ∈ s → w s = 0 := fun s hs => by simp [hw, hs]
      have dec : z = z0 + cone x w := by
        funext s
        by_cases hs : x ∈ s
        · simp [hz0, hw, cone, hs, insert_erase hs]
        · simp [hz0, cone, hs]
      have z0supp : Supp (K.filter (· ⊆ E.erase x)) (E.erase x) z0 := by
        intro s hs
        simp only [hz0] at hs
        split_ifs at hs with hxs
        · exact absurd rfl hs
        · obtain ⟨h2, h3⟩ := hz s hs
          have h4 : s ⊆ E.erase x := fun y hy => mem_erase.2 ⟨fun e => hxs (e ▸ hy), h2 hy⟩
          exact ⟨h4, (freeR s h4).2 h3⟩
      have wne : ∀ s, w s ≠ 0 → x ∉ s ∧ z (insert x s) ≠ 0 := by
        intro s hs
        simp only [hw] at hs
        split_ifs at hs with hxs
        · exact absurd rfl hs
        · exact ⟨hxs, hs⟩
      -- the two parts of the boundary of `z`
      have split : bd z0 + w + cone x (bd w) = 0 := by
        rw [add_assoc, ← bd_cone x w hwv, ← bd_add, ← dec, hbz]
      have bdv : ∀ u : Chain α, (∀ s, x ∈ s → u s = 0) → ∀ s, x ∈ s → bd u s = 0 := by
        intro u hu s hs
        exact sum_eq_zero fun y _ => hu _ (mem_insert_of_mem hs)
      have hbw : bd w = 0 := by
        funext s
        by_cases hs : x ∈ s
        · exact bdv w hwv s hs
        · have := congrFun split (insert x s)
          simp only [Pi.add_apply, Pi.zero_apply, cone, if_pos (mem_insert_self x s),
            erase_insert hs] at this
          rwa [bdv z0 hz0v _ (mem_insert_self _ _), hwv _ (mem_insert_self _ _),
            zero_add, zero_add] at this
      have hbz0 : bd z0 = w := by
        rw [hbw] at split
        have hc0 : cone x (0 : Chain α) = 0 := by
          funext s; simp [cone]
        rw [hc0, add_zero] at split
        funext s
        have := congrFun split s
        simp only [Pi.add_apply, Pi.zero_apply] at this
        have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact key _ _ this
      -- `u` fills `w` inside the link
      have hu : ∃ u : Chain α, (∀ s, x ∈ s → u s = 0) ∧ bd u = w ∧
          Supp (K.filter (· ⊆ E.erase x)) (E.erase x) u ∧
          Supp K E (cone x u) := by
        by_cases hxK : {x} ∈ K
        · have acL := ih _ hlt (contract h hxE hxK) hE' rfl
          have freeL : ∀ s, x ∉ s →
              (Free ((K.filter (x ∈ ·)).image (·.erase x)) s ↔ Free K (insert x s)) := by
            intro s hxs
            constructor
            · intro hf G hG
              have h5 : G.erase x ⊆ s := by
                intro y hy
                rw [mem_erase] at hy
                rcases mem_insert.1 (hG hy.2) with e | e
                · exact absurd e hy.1
                · exact e
              obtain ⟨M, hM, e⟩ := mem_image.1 (hf _ h5)
              rw [mem_filter] at hM
              have hMx : insert x (G.erase x) ∈ K := by
                rw [← e, insert_erase hM.2]; exact hM.1
              by_cases hxG : x ∈ G
              · rwa [insert_erase hxG] at hMx
              · rw [Finset.erase_eq_of_notMem hxG] at hMx
                have e2 : insert x G ∩ E.erase x = G := by
                  ext y
                  simp only [mem_inter, mem_insert, mem_erase]
                  constructor
                  · rintro ⟨rfl | hy, hne, _⟩
                    · exact absurd rfl hne
                    · exact hy
                  · intro hy
                    exact ⟨Or.inr hy, fun e => hxG (e ▸ hy),
                      h.subset_ground _ hMx (mem_insert_of_mem hy)⟩
                rw [← e2]; exact h.inter_mem _ hMx _ hx
            · intro hf G hG
              refine mem_image.2 ⟨insert x G, mem_filter.2 ⟨?_, mem_insert_self _ _⟩, ?_⟩
              · exact hf _ (insert_subset_insert _ hG)
              · exact erase_insert fun c => hxs (hG c)
          have wsupp : Supp ((K.filter (x ∈ ·)).image (·.erase x)) (E.erase x) w := by
            intro s hs
            obtain ⟨hxs, h2⟩ := wne s hs
            obtain ⟨h3, h4⟩ := hz _ h2
            exact ⟨fun y hy => mem_erase.2 ⟨fun e => hxs (e ▸ hy), h3 (mem_insert_of_mem hy)⟩,
              (freeL s hxs).2 h4⟩
          obtain ⟨u, husupp, hbu⟩ := acL w wsupp hbw
          have hux : ∀ s, x ∈ s → u s = 0 := by
            intro s hs
            by_contra hc
            exact notMem_erase x E ((husupp s hc).1 hs)
          refine ⟨u, hux, hbu, ?_, ?_⟩
          · intro s hs
            obtain ⟨h2, h3⟩ := husupp s hs
            have hxs : x ∉ s := fun c => notMem_erase x E (h2 c)
            refine ⟨h2, (freeR s h2).2 fun G hG => ?_⟩
            exact (freeL s hxs).1 h3 G (hG.trans (subset_insert _ _))
          · intro s hs
            simp only [cone] at hs
            split_ifs at hs with hxs
            · obtain ⟨h2, h3⟩ := husupp _ hs
              have := (freeL _ (notMem_erase x s)).1 h3
              rw [insert_erase hxs] at this
              refine ⟨?_, this⟩
              rw [← insert_erase hxs]
              exact insert_subset hxE (h2.trans (erase_subset _ _))
            · exact absurd rfl hs
        · have w0 : w = 0 := by
            funext s
            by_contra hc
            obtain ⟨_, h2⟩ := wne s hc
            exact hxK ((hz _ h2).2 {x} (by simp))
          refine ⟨0, fun _ _ => rfl, by rw [bd_zero, w0], fun s hs => absurd rfl hs, ?_⟩
          intro s hs
          simp [cone] at hs
      obtain ⟨u, hux, hbu, husupp, hcu⟩ := hu
      have cyc : bd (z0 + u) = 0 := by
        rw [bd_add, hbz0, hbu]
        funext s; exact two_zero _
      have sum_supp : Supp (K.filter (· ⊆ E.erase x)) (E.erase x) (z0 + u) := by
        intro s hs
        by_cases h0 : z0 s = 0
        · exact husupp s (by simpa [h0] using hs)
        · exact z0supp s h0
      obtain ⟨v, hv, hbv⟩ := acR _ sum_supp cyc
      have vx : ∀ s, x ∈ s → v s = 0 := by
        intro s hs
        by_contra hc
        exact notMem_erase x E ((hv s hc).1 hs)
      refine ⟨v + cone x u, ?_, ?_⟩
      · intro s hs
        by_cases h0 : v s = 0
        · exact hcu s (by simpa [h0] using hs)
        · exact suppR v hv s h0
      · rw [bd_add, hbv, bd_cone x u hux, hbu, dec]
        funext s
        have key : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
        exact key _ _ _

/-! ## Chains in two variables -/

abbrev Chain2 (α : Type*) := Finset α → Finset α → ZMod 2

/-- The boundary on products of nonempty faces. -/
def bd2 (c : Chain2 α) : Chain2 α := fun s t =>
  if s.Nonempty ∧ t.Nonempty then
    bd (fun s' => c s' t) s + bd (c s) t
  else 0

def swp (c : Chain2 α) : Chain2 α := fun s t => c t s

/-- Lives on pairs of disjoint nonempty faces. -/
def Del (c : Chain2 α) : Prop := ∀ s t, c s t ≠ 0 → s.Nonempty ∧ t.Nonempty ∧ Disjoint s t

lemma bd2_add (c d : Chain2 α) : bd2 (c + d) = bd2 c + bd2 d := by
  funext s t
  simp only [bd2, bd, Pi.add_apply, sum_add_distrib]
  split_ifs <;> ring

lemma bd2_swp (c : Chain2 α) : bd2 (swp c) = swp (bd2 c) := by
  funext s t
  simp only [bd2, swp, and_comm]
  split_ifs
  · exact add_comm _ _
  · rfl

lemma bd2_bd2 (c : Chain2 α) : bd2 (bd2 c) = 0 := by
  funext s t
  by_cases h : s.Nonempty ∧ t.Nonempty
  · have e1 : bd (fun s' => bd2 c s' t) s
        = bd (bd (fun s' => c s' t)) s + bd (fun s' => bd (c s') t) s := by
      simp only [bd, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [bd2, if_pos (And.intro (insert_nonempty x s) h.2), bd]
    have e2 : bd (bd2 c s) t
        = bd (fun t' => bd (fun s' => c s' t') s) t + bd (bd (c s)) t := by
      simp only [bd, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [bd2, if_pos (And.intro h.1 (insert_nonempty x t)), bd]
    have e3 : bd (fun s' => bd (c s') t) s = bd (fun t' => bd (fun s' => c s' t') s) t := by
      simp only [bd]
      rw [sum_comm]
    have : bd2 (bd2 c) s t = bd (fun s' => bd2 c s' t) s + bd (bd2 c s) t := by
      rw [bd2, if_pos h]
    rw [this, e1, e2, e3, bd_bd, bd_bd]
    simp only [Pi.zero_apply, zero_add, add_zero]
    exact two_zero _
  · rw [bd2, if_neg h]; rfl

lemma Del.bd2 {c : Chain2 α} (hc : Del c) : Del (bd2 c) := by
  intro s t h
  unfold RadonGeometry.bd2 at h
  split_ifs at h with hne
  · refine ⟨hne.1, hne.2, ?_⟩
    by_contra hd
    apply h
    have h1 : bd (fun s' => c s' t) s = 0 := by
      refine sum_eq_zero fun x _ => ?_
      by_contra h2
      exact hd (Disjoint.mono_left (subset_insert _ _) (hc _ _ h2).2.2)
    have h2 : bd (c s) t = 0 := by
      refine sum_eq_zero fun x _ => ?_
      by_contra h3
      exact hd (Disjoint.mono_right (subset_insert _ _) (hc _ _ h3).2.2)
    rw [h1, h2, add_zero]
  · exact absurd rfl h

/-- A swap-invariant chain on the deleted product is a norm. -/
lemma norm_of_inv {c : Chain2 α} (hc : Del c) (h : c + swp c = 0) :
    ∃ F, Del F ∧ c = F + swp F := by
  let r : Finset α → ℕ := fun s => (Fintype.equivFin (Finset α) s : ℕ)
  have rinj : ∀ s t, r s = r t → s = t := fun s t e =>
    (Fintype.equivFin (Finset α)).injective (Fin.ext e)
  have sym : ∀ s t, c t s = c s t := by
    intro s t
    have := congrFun (congrFun h s) t
    have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    exact key _ _ this
  refine ⟨fun s t => if r s < r t then c s t else 0, ?_, ?_⟩
  · intro s t hs
    dsimp only at hs
    split_ifs at hs
    · exact hc s t hs
    · exact absurd rfl hs
  · funext s t
    simp only [Pi.add_apply, swp]
    rcases lt_trichotomy (r s) (r t) with h1 | h1 | h1
    · rw [if_pos h1, if_neg (by omega), add_zero]
    · have : s = t := rinj _ _ h1
      subst this
      simp only [lt_irrefl, if_false, add_zero]
      by_contra hne
      obtain ⟨hn, _, hd⟩ := hc s s hne
      exact hn.ne_empty (disjoint_self_iff_empty s |>.1 hd)
    · rw [if_neg (by omega), if_pos h1, zero_add, sym]

/-- Number of vertex pairs, mod 2. -/
def aug (c : Chain2 α) : ZMod 2 := ∑ a, ∑ b, c {a} {b}

lemma pairs_cancel (f : Finset α → ZMod 2) :
    ∑ a : α, ∑ x ∈ univ \ {a}, f (insert x {a}) = 0 := by
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, x⟩ _
    dsimp only
    rw [pair_comm x a]
    exact two_zero _
  · rintro ⟨a, x⟩ hp _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    simp only [mem_sigma, mem_univ, true_and, mem_sdiff, mem_singleton] at hp
    exact hp h.1
  · rintro ⟨a, x⟩ hp
    simp only [mem_sigma, mem_univ, true_and, mem_sdiff, mem_singleton] at hp ⊢
    exact Ne.symm hp
  · intro p _; rfl

lemma aug_bd2 (c : Chain2 α) : aug (bd2 c) = 0 := by
  have e : ∀ a b : α, bd2 c {a} {b}
      = bd (fun s => c s {b}) {a} + bd (c {a}) {b} := by
    intro a b
    rw [bd2, if_pos ⟨singleton_nonempty a, singleton_nonempty b⟩]
  simp only [aug, e, sum_add_distrib]
  have h1 : ∑ a : α, ∑ b : α, bd (fun s => c s {b}) {a} = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun b _ => pairs_cancel (fun s => c s {b})
  have h2 : ∑ a : α, ∑ b : α, bd (c {a}) {b} = 0 :=
    sum_eq_zero fun a _ => pairs_cancel (c {a})
  rw [h1, h2, add_zero]

lemma aug_norm (F : Chain2 α) : aug (F + swp F) = 0 := by
  simp only [aug, Pi.add_apply, swp, sum_add_distrib]
  rw [sum_comm (f := fun a b => F {b} {a})]
  exact two_zero _

/-! ## The theorem -/

lemma subset_hull (K : Finset (Finset α)) (A : Finset α) : A ⊆ hull K A := fun x hx =>
  mem_filter.2 ⟨mem_univ _, fun _ _ h => h hx⟩

lemma hull_mono (K : Finset (Finset α)) {A B : Finset α} (h : A ⊆ B) : hull K A ⊆ hull K B := by
  intro x hx
  rw [hull, mem_filter] at hx ⊢
  exact ⟨hx.1, fun C hC hB => hx.2 C hC (h.trans hB)⟩

lemma hull_mem {K : Finset (Finset α)} (h : IsGeometry univ K) (A : Finset α) : hull K A ∈ K := by
  have key : ∀ S : Finset (Finset α), S ⊆ K →
      univ.filter (fun x => ∀ C ∈ S, x ∈ C) ∈ K := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simpa using h.ground_mem
    | insert C S hC ih =>
      intro hS
      have e : univ.filter (fun x => ∀ D ∈ insert C S, x ∈ D)
          = C ∩ univ.filter (fun x => ∀ D ∈ S, x ∈ D) := by
        ext x; simp
      rw [e]
      exact h.inter_mem _ (hS (mem_insert_self _ _)) _ (ih ((subset_insert _ _).trans hS))
  have e : hull K A = univ.filter (fun x => ∀ C ∈ K.filter (A ⊆ ·), x ∈ C) := by
    ext x; simp [hull]
  rw [e]; exact key _ (filter_subset _ _)

/-- Core form: a set of `2h` points has a Radon partition. -/
theorem radon_core {K : Finset (Finset α)} (hK : IsGeometry univ K) (k : ℕ)
    (helly : ∀ F, Free K F → F.card ≤ k + 1) (A : Finset α) (hA : A.card = 2 * k + 2) :
    ∃ B ⊆ A, B.Nonempty ∧ (A \ B).Nonempty ∧ (hull K B ∩ hull K (A \ B)).Nonempty := by
  by_contra hcon
  have disj : ∀ B ⊆ A, B.Nonempty → (A \ B).Nonempty →
      Disjoint (hull K B) (hull K (A \ B)) := by
    intro B hB h1 h2
    rw [disjoint_iff_inter_eq_empty]
    by_contra h3
    exact hcon ⟨B, hB, h1, h2, nonempty_iff_ne_empty.2 h3⟩
  -- every nonempty hull has an acyclic free complex
  have ac : ∀ B : Finset α, B.Nonempty → Acyclic K (hull K B) := by
    intro B hB z hz hbz
    have hne : (hull K B).Nonempty := hB.mono (subset_hull K B)
    have freeR : ∀ s, s ⊆ hull K B → (Free (K.filter (· ⊆ hull K B)) s ↔ Free K s) := by
      intro s hs
      constructor
      · intro hf G hG; exact (mem_filter.1 (hf G hG)).1
      · intro hf G hG; exact mem_filter.2 ⟨hf G hG, hG.trans hs⟩
    obtain ⟨d, hd, hbd⟩ := acyclic (restrict hK (hull_mem hK B)) hne z
      (fun s hs => ⟨(hz s hs).1, (freeR s (hz s hs).1).2 (hz s hs).2⟩) hbz
    exact ⟨d, fun s hs => ⟨(hd s hs).1, (freeR s (hd s hs).1).1 (hd s hs).2⟩, hbd⟩
  -- the chain map from the simplex on `A`
  let δ : Chain α := fun s => if s = ∅ then 1 else 0
  have bdδ : bd δ = 0 := by
    funext s
    exact sum_eq_zero fun x _ => if_neg (insert_ne_empty _ _)
  have build : ∀ n, ∃ φ : Finset α → Chain α, φ ∅ = δ ∧ ∀ B : Finset α, B.Nonempty → B.card ≤ n →
      bd (φ B) = ∑ b ∈ B, φ (B.erase b) ∧ Supp K (hull K B) (φ B) ∧
        ∀ s, φ B s ≠ 0 → s.card = B.card := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => δ, rfl, fun B hB h => ?_⟩
      have := hB.card_pos; omega
    | succ n ih =>
      obtain ⟨φ, h0, hφ⟩ := ih
      -- properties of the faces of a set of size n+1
      have face : ∀ B : Finset α, B.card = n + 1 → ∀ b ∈ B,
          Supp K (hull K B) (φ (B.erase b)) ∧
          (∀ s, φ (B.erase b) s ≠ 0 → s.card = n) := by
        intro B hB b hb
        have hc : (B.erase b).card = n := by rw [card_erase_of_mem hb]; omega
        rcases (B.erase b).eq_empty_or_nonempty with e | e
        · rw [e, h0]
          refine ⟨fun s hs => ?_, fun s hs => ?_⟩
          · simp only [δ, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs
            subst hs
            refine ⟨empty_subset _, fun G hG => ?_⟩
            rw [subset_empty.1 hG]; exact hK.empty_mem
          · simp only [δ, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs
            rw [e] at hc
            rw [hs]; simpa using hc
        · obtain ⟨_, hs, hd⟩ := hφ _ e hc.le
          exact ⟨fun s h => ⟨(hs s h).1.trans (hull_mono K (erase_subset _ _)), (hs s h).2⟩,
            fun s h => hc ▸ hd s h⟩
      have ex : ∀ B : Finset α, ∃ c : Chain α, B.card = n + 1 →
          bd c = ∑ b ∈ B, φ (B.erase b) ∧ Supp K (hull K B) c ∧
            ∀ s, c s ≠ 0 → s.card = B.card := by
        intro B
        by_cases hB : B.card = n + 1
        swap
        · exact ⟨0, fun h => absurd h hB⟩
        have hne : B.Nonempty := card_pos.1 (by omega)
        set z : Chain α := ∑ b ∈ B, φ (B.erase b) with hz
        have zsupp : Supp K (hull K B) z := by
          intro s hs
          rw [hz, Finset.sum_apply] at hs
          obtain ⟨b, hb, h2⟩ := exists_ne_zero_of_sum_ne_zero hs
          exact (face B hB b hb).1 s h2
        have zdeg : ∀ s, z s ≠ 0 → s.card = n := by
          intro s hs
          rw [hz, Finset.sum_apply] at hs
          obtain ⟨b, hb, h2⟩ := exists_ne_zero_of_sum_ne_zero hs
          exact (face B hB b hb).2 s h2
        have zcyc : bd z = 0 := by
          have lin : bd z = ∑ b ∈ B, bd (φ (B.erase b)) := by
            funext s
            simp only [hz, bd, Finset.sum_apply]
            rw [sum_comm]
          rcases Nat.eq_zero_or_pos n with hn | hn
          · rw [lin]
            refine sum_eq_zero fun b hb => ?_
            have : B.erase b = ∅ := card_eq_zero.1 (by rw [card_erase_of_mem hb]; omega)
            rw [this, h0, bdδ]
          · have e : ∀ b ∈ B, bd (φ (B.erase b))
                = ∑ b' ∈ B.erase b, φ ((B.erase b).erase b') := by
              intro b hb
              have hc : (B.erase b).card = n := by rw [card_erase_of_mem hb]; omega
              exact (hφ _ (card_pos.1 (by omega)) hc.le).1
            rw [lin, sum_congr rfl e, sum_sigma']
            refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · rintro ⟨a, b⟩ _
              dsimp only
              rw [erase_right_comm]
              funext s; exact two_zero _
            · rintro ⟨a, b⟩ hp _ h
              simp only [Sigma.mk.injEq, heq_eq_eq] at h
              simp only [mem_sigma, mem_erase] at hp
              exact hp.2.1 h.1
            · rintro ⟨a, b⟩ hp
              simp only [mem_sigma, mem_erase] at hp ⊢
              exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
            · intro p _; rfl
        obtain ⟨d, hd, hbd⟩ := ac B hne z zsupp zcyc
        refine ⟨fun s => if s.card = n + 1 then d s else 0, fun _ => ⟨?_, ?_, ?_⟩⟩
        · funext s
          by_cases hs : s.card = n
          · rw [← hbd]
            refine sum_congr rfl fun x hx => ?_
            dsimp only
            rw [if_pos]
            rw [card_insert_of_notMem (mem_sdiff.1 hx).2, hs]
          · have : z s = 0 := by
              by_contra hc; exact hs (zdeg s hc)
            rw [this]
            refine sum_eq_zero fun x hx => if_neg ?_
            rw [card_insert_of_notMem (mem_sdiff.1 hx).2]; omega
        · intro s hs
          dsimp only at hs
          split_ifs at hs
          · exact hd s hs
          · exact absurd rfl hs
        · intro s hs
          dsimp only at hs
          split_ifs at hs with h2
          · omega
          · exact absurd rfl hs
      choose ψ hψ using ex
      refine ⟨fun B => if B.card = n + 1 then ψ B else φ B, ?_, fun B hB hn => ?_⟩
      · simp [h0]
      have low : ∀ b ∈ B, (if (B.erase b).card = n + 1 then ψ (B.erase b) else φ (B.erase b))
          = φ (B.erase b) := by
        intro b hb
        rw [if_neg]
        rw [card_erase_of_mem hb]; omega
      dsimp only
      rw [sum_congr rfl low]
      by_cases hB1 : B.card = n + 1
      · rw [if_pos hB1]; exact hψ B hB1
      · rw [if_neg hB1]; exact hφ B hB (by omega)
  obtain ⟨φ, h0, hφ⟩ := build A.card
  have hbd : ∀ B ⊆ A, B.Nonempty → bd (φ B) = ∑ b ∈ B, φ (B.erase b) := fun B hB h =>
    (hφ B h (card_le_card hB)).1
  have hsupp : ∀ B ⊆ A, B.Nonempty → Supp K (hull K B) (φ B) := fun B hB h =>
    (hφ B h (card_le_card hB)).2.1
  have hdeg : ∀ B ⊆ A, ∀ s, φ B s ≠ 0 → s.card = B.card := by
    intro B hB s hs
    rcases B.eq_empty_or_nonempty with e | e
    · rw [e, h0] at hs
      simp only [δ, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs
      rw [e, hs]
    · exact (hφ B e (card_le_card hB)).2.2 s hs
  have big : ∀ B ⊆ A, k + 1 < B.card → φ B = 0 := by
    intro B hB h
    funext s
    by_contra hc
    have hne : B.Nonempty := card_pos.1 (by omega)
    have h1 := helly s (hsupp B hB hne s hc).2
    have h2 := hdeg B hB s hc
    omega
  have nil : ∀ B ⊆ A, B.Nonempty → φ B ∅ = 0 := by
    intro B hB h
    by_contra hc
    have h2 := hdeg B hB ∅ hc
    rw [card_empty] at h2
    have := h.card_pos
    omega
  -- the products
  let G : Finset α → Finset α → Chain2 α := fun B C =>
    if B.Nonempty ∧ C.Nonempty then fun s t => φ B s * φ C t else 0
  have bdG : ∀ B C : Finset α, B ⊆ A → C ⊆ A →
      bd2 (G B C) = ∑ b ∈ B, G (B.erase b) C + ∑ c ∈ C, G B (C.erase c) := by
    intro B C hB hC
    by_cases hne : B.Nonempty ∧ C.Nonempty
    swap
    · have z1 : G B C = 0 := if_neg hne
      have z2 : ∑ b ∈ B, G (B.erase b) C = 0 := by
        refine sum_eq_zero fun b hb => if_neg fun h => hne ⟨⟨b, hb⟩, h.2⟩
      have z3 : ∑ c ∈ C, G B (C.erase c) = 0 := by
        refine sum_eq_zero fun c hc => if_neg fun h => hne ⟨h.1, ⟨c, hc⟩⟩
      rw [z1, z2, z3, add_zero]
      funext s t; simp [bd2, bd]
    have val : ∀ B' C' : Finset α, B' ⊆ A → C' ⊆ A → ∀ s t : Finset α, s.Nonempty → t.Nonempty →
        G B' C' s t = φ B' s * φ C' t := by
      intro B' C' hB' hC' s t hs ht
      by_cases h : B'.Nonempty ∧ C'.Nonempty
      · simp only [G, if_pos h]
      · simp only [G, if_neg h, Pi.zero_apply]
        rcases not_and_or.1 h with h | h
        · rw [not_nonempty_iff_eq_empty.1 h, h0]
          simp [δ, hs.ne_empty]
        · rw [not_nonempty_iff_eq_empty.1 h, h0]
          simp [δ, ht.ne_empty]
    funext s t
    simp only [Pi.add_apply, Finset.sum_apply]
    by_cases hst : s.Nonempty ∧ t.Nonempty
    swap
    · rw [bd2, if_neg hst]
      have vanish : ∀ B' C' : Finset α, B' ⊆ A → C' ⊆ A → G B' C' s t = 0 := by
        intro B' C' hB' hC'
        by_cases h : B'.Nonempty ∧ C'.Nonempty
        · simp only [G, if_pos h]
          rcases not_and_or.1 hst with h1 | h1
          · rw [not_nonempty_iff_eq_empty.1 h1, nil B' hB' h.1, zero_mul]
          · rw [not_nonempty_iff_eq_empty.1 h1, nil C' hC' h.2, mul_zero]
        · simp only [G, if_neg h, Pi.zero_apply]
      rw [sum_eq_zero fun b _ => vanish _ _ ((erase_subset _ _).trans hB) hC,
        sum_eq_zero fun c _ => vanish _ _ hB ((erase_subset _ _).trans hC), add_zero]
    rw [bd2, if_pos hst]
    congr 1
    · have : (fun s' => G B C s' t) = fun s' => φ B s' * φ C t := by
        funext s'; simp only [G, if_pos hne]
      rw [this]
      have : bd (fun s' => φ B s' * φ C t) s = bd (φ B) s * φ C t := by
        simp only [bd, sum_mul]
      rw [this, hbd B hB hne.1, Finset.sum_apply, sum_mul]
      exact sum_congr rfl fun b _ =>
        (val _ _ ((erase_subset _ _).trans hB) hC s t hst.1 hst.2).symm
    · have : G B C s = fun t' => φ B s * φ C t' := by
        funext t'; simp only [G, if_pos hne]
      rw [this]
      have : bd (fun t' => φ B s * φ C t') t = φ B s * bd (φ C) t := by
        simp only [bd, mul_sum]
      rw [this, hbd C hC hne.2, Finset.sum_apply, mul_sum]
      exact sum_congr rfl fun c _ =>
        (val _ _ hB ((erase_subset _ _).trans hC) s t hst.1 hst.2).symm
  have delG : ∀ B C : Finset α, B ⊆ A → C ⊆ A \ B → Del (G B C) := by
    intro B C hB hC s t h
    by_cases hne : B.Nonempty ∧ C.Nonempty
    swap
    · simp only [G, if_neg hne, Pi.zero_apply, ne_eq, not_true] at h
    simp only [G, if_pos hne] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have s1 := hsupp B hB hne.1 s h1
    have s2 := hsupp C (hC.trans sdiff_subset) hne.2 t h2
    refine ⟨?_, ?_, (disj B hB hne.1 (hne.2.mono hC)).mono s1.1 (s2.1.trans (hull_mono K hC))⟩
    · exact card_pos.1 (hdeg B hB s h1 ▸ hne.1.card_pos)
    · exact card_pos.1 (hdeg C (hC.trans sdiff_subset) t h2 ▸ hne.2.card_pos)
  -- enumerate `A`
  obtain ⟨l, hl, hlA⟩ : ∃ l : List α, l.Nodup ∧ l.toFinset = A :=
    ⟨A.toList, A.nodup_toList, A.toList_toFinset⟩
  have llen : l.length = 2 * k + 2 := by
    rw [← hA, ← hlA, List.toFinset_card_of_nodup hl]
  let P : ℕ → Finset α := fun j => (l.take j).toFinset
  have PA : ∀ j, P j ⊆ A := by
    intro j x hx
    rw [← hlA]
    exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hx))
  have Psucc : ∀ j (hj : j < l.length), P (j + 1) = insert l[j] (P j) ∧ l[j] ∉ P j := by
    intro j hj
    have e : l.take (j + 1) = l.take j ++ [l[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
    constructor
    · ext x
      simp only [P, e, List.mem_toFinset, List.mem_append, List.mem_singleton, mem_insert]
      exact or_comm
    · intro hc
      have nd : (l.take (j + 1)).Nodup := hl.sublist (List.take_sublist _ _)
      rw [e, List.nodup_append] at nd
      exact nd.2.2 _ (List.mem_toFinset.1 hc) _ (List.mem_singleton_self _) rfl
  -- `E j`: ordered splittings of the first `j+2` points with the last one on the left
  let Ech : ℕ → Chain2 α := fun j =>
    if hj : j + 1 < l.length then
      ∑ B0 ∈ (P (j + 1)).powerset, G (insert l[j+1] B0) (P (j + 1) \ B0)
    else 0
  -- the sum over all splittings of `Q`
  let All : Finset α → Chain2 α := fun Q => ∑ B ∈ Q.powerset, G B (Q \ B)
  have split : ∀ (Q : Finset α) (z : α), z ∉ Q →
      All (insert z Q) = (∑ B0 ∈ Q.powerset, G (insert z B0) (Q \ B0))
        + swp (∑ B0 ∈ Q.powerset, G (insert z B0) (Q \ B0)) := by
    intro Q z hz
    have sw : ∀ B C : Finset α, swp (G B C) = G C B := by
      intro B C
      funext s t
      by_cases h : B.Nonempty ∧ C.Nonempty
      · simp only [swp, G, if_pos h, if_pos h.symm, mul_comm]
      · have h' : ¬(C.Nonempty ∧ B.Nonempty) := fun c => h c.symm
        simp only [swp, G, if_neg h, if_neg h', Pi.zero_apply]
    have swsum : swp (∑ B0 ∈ Q.powerset, G (insert z B0) (Q \ B0))
        = ∑ B0 ∈ Q.powerset, G B0 (insert z Q \ B0) := by
      have l1 : swp (∑ B0 ∈ Q.powerset, G (insert z B0) (Q \ B0))
          = ∑ B0 ∈ Q.powerset, G (Q \ B0) (insert z B0) := by
        funext s t
        simp only [swp, Finset.sum_apply]
        exact sum_congr rfl fun B0 _ => congrFun (congrFun (sw _ _) s) t
      rw [l1]
      refine sum_nbij' (fun B0 => Q \ B0) (fun B0 => Q \ B0) ?_ ?_ ?_ ?_ ?_
      · intro B0 _; exact mem_powerset.2 sdiff_subset
      · intro B0 _; exact mem_powerset.2 sdiff_subset
      · intro B0 h; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 h)
      · intro B0 h; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 h)
      · intro B0 h
        have hB0 := mem_powerset.1 h
        congr 1
        rw [insert_sdiff_of_notMem _ (fun c => hz (mem_sdiff.1 c).1),
          Finset.sdiff_sdiff_eq_self hB0]
    rw [swsum]
    simp only [All]
    rw [Finset.sum_powerset_insert hz, add_comm]
    congr 1
    refine sum_congr rfl fun B0 _ => ?_
    congr 1
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hz]
  have key : ∀ j (hj : j + 2 < l.length), bd2 (Ech (j + 1)) = Ech j + swp (Ech j) := by
    intro j hj
    have hj1 : j + 1 < l.length := by omega
    obtain ⟨e1, n1⟩ := Psucc (j + 1) hj1
    set z := l[j + 2] with hz
    set Q := P (j + 2) with hQ
    have zQ : z ∉ Q := (Psucc (j + 2) hj).2
    have QA : Q ⊆ A := PA _
    have zA : z ∈ A := by rw [← hlA]; exact List.mem_toFinset.2 (List.getElem_mem _)
    have lhs : bd2 (Ech (j + 1)) = All Q := by
      have e0 : Ech (j + 1) = ∑ B0 ∈ Q.powerset, G (insert z B0) (Q \ B0) := by
        simp only [Ech, dif_pos (show j + 1 + 1 < l.length from hj)]
        rfl
      have lin : bd2 (∑ B0 ∈ Q.powerset, G (insert z B0) (Q \ B0))
          = ∑ B0 ∈ Q.powerset, bd2 (G (insert z B0) (Q \ B0)) := by
        have : ∀ S : Finset (Finset α), bd2 (∑ B0 ∈ S, G (insert z B0) (Q \ B0))
            = ∑ B0 ∈ S, bd2 (G (insert z B0) (Q \ B0)) := by
          intro S
          induction S using Finset.induction with
          | empty => funext s t; simp [bd2, bd]
          | insert a S ha ih => rw [sum_insert ha, sum_insert ha, bd2_add, ih]
        exact this _
      have each : ∀ B0 ∈ Q.powerset, bd2 (G (insert z B0) (Q \ B0))
          = G B0 (Q \ B0) + ((∑ b ∈ B0, G (insert z (B0.erase b)) (Q \ B0))
            + ∑ c ∈ Q \ B0, G (insert z B0) ((Q \ B0).erase c)) := by
        intro B0 h
        have hB0 := mem_powerset.1 h
        have zB : z ∉ B0 := fun c => zQ (hB0 c)
        rw [bdG _ _ (insert_subset zA (hB0.trans QA)) (sdiff_subset.trans QA),
          sum_insert zB, erase_insert zB, add_assoc]
        congr 2
        refine sum_congr rfl fun b hb => ?_
        rw [erase_insert_of_ne]
        rintro rfl; exact zB hb
      have cancel : (∑ B0 ∈ Q.powerset, ∑ b ∈ B0, G (insert z (B0.erase b)) (Q \ B0))
          = ∑ B1 ∈ Q.powerset, ∑ c ∈ Q \ B1, G (insert z B1) ((Q \ B1).erase c) := by
        rw [sum_sigma', sum_sigma']
        refine sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨B0, b⟩ h
          simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
          exact ⟨(erase_subset _ _).trans h.1, h.1 h.2, notMem_erase _ _⟩
        · rintro ⟨B1, c⟩ h
          simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
          exact ⟨insert_subset h.2.1 h.1, mem_insert_self _ _⟩
        · rintro ⟨B0, b⟩ h
          simp only [mem_sigma] at h
          simp only [insert_erase h.2]
        · rintro ⟨B1, c⟩ h
          simp only [mem_sigma, mem_sdiff] at h
          simp only [erase_insert h.2.2]
        · rintro ⟨B0, b⟩ h
          simp only [mem_sigma, mem_powerset] at h
          congr 1
          ext y
          by_cases hy : y = b
          · subst hy; simp [h.2]
          · simp [hy]
      rw [e0, lin, sum_congr rfl each, sum_add_distrib, sum_add_distrib, cancel]
      have dbl : ∀ c : Chain2 α, c + c = 0 := by
        intro c; funext s t; exact two_zero _
      rw [dbl, add_zero]
    have rhs : All Q = Ech j + swp (Ech j) := by
      have e0 : Ech j = ∑ B0 ∈ (P (j+1)).powerset, G (insert l[j+1] B0) (P (j+1) \ B0) := by
        simp only [Ech, dif_pos hj1]
      rw [e0, ← split _ _ n1, ← e1]
    rw [lhs, rhs]
  -- the top chain is invariant
  have llt : 2 * k + 1 < l.length := by omega
  have top : Ech (2 * k) + swp (Ech (2 * k)) = 0 := by
    obtain ⟨e1, n1⟩ := Psucc (2 * k + 1) llt
    have e0 : Ech (2 * k)
        = ∑ B0 ∈ (P (2*k+1)).powerset, G (insert l[2*k+1] B0) (P (2*k+1) \ B0) := by
      simp only [Ech, dif_pos llt]
    have full : P (2 * k + 1 + 1) = A := by
      simp only [P]
      rw [List.take_of_length_le (by omega), hlA]
    rw [e0, ← split _ _ n1, ← e1, full]
    funext s t
    simp only [All, Finset.sum_apply, Pi.zero_apply]
    by_contra hne
    -- only splittings into two halves survive
    have half : ∀ s : Finset α, ∀ B ⊆ A, G B (A \ B) s t ≠ 0 →
        s.card = k + 1 ∧ t.card = k + 1 := by
      intro s B hB h
      by_cases hn : B.Nonempty ∧ (A \ B).Nonempty
      swap
      · simp only [G, if_neg hn, Pi.zero_apply, ne_eq, not_true] at h
      simp only [G, if_pos hn] at h
      have h1 := left_ne_zero_of_mul h
      have h2 := right_ne_zero_of_mul h
      have d1 := hdeg B hB s h1
      have d2 := hdeg _ sdiff_subset t h2
      have a1 := helly s (hsupp B hB hn.1 s h1).2
      have a2 := helly t (hsupp _ sdiff_subset hn.2 t h2).2
      have := card_sdiff_add_card_eq_card hB
      omega
    obtain ⟨B₀, hB₀, hB₀ne⟩ := exists_ne_zero_of_sum_ne_zero hne
    have ht : t.card = k + 1 := (half s _ (mem_powerset.1 hB₀) hB₀ne).2
    have htne : t.Nonempty := card_pos.1 (by omega)
    set w : Chain α := fun s' => ∑ B ∈ A.powerset, G B (A \ B) s' t with hw
    have Ane : A.Nonempty := card_pos.1 (by omega)
    have wsupp : Supp K (hull K A) w := by
      intro s' h
      obtain ⟨B, hB, h'⟩ := exists_ne_zero_of_sum_ne_zero h
      have hB' := mem_powerset.1 hB
      by_cases hn : B.Nonempty ∧ (A \ B).Nonempty
      swap
      · simp only [G, if_neg hn, Pi.zero_apply, ne_eq, not_true] at h'
      simp only [G, if_pos hn] at h'
      have := hsupp B hB' hn.1 s' (left_ne_zero_of_mul h')
      exact ⟨this.1.trans (hull_mono K hB'), this.2⟩
    have wdeg : ∀ s', w s' ≠ 0 → s'.card = k + 1 := by
      intro s' h
      obtain ⟨B, hB, h'⟩ := exists_ne_zero_of_sum_ne_zero h
      exact (half s' _ (mem_powerset.1 hB) h').1
    have wcyc : bd w = 0 := by
      funext u
      by_cases hu : u.card = k
      swap
      · refine sum_eq_zero fun x hx => ?_
        by_contra h
        have := wdeg _ h
        rw [card_insert_of_notMem (mem_sdiff.1 hx).2] at this
        omega
      have expand : ∀ s' : Finset α, w s' = ∑ B ∈ A.powerset, φ B s' * φ (A \ B) t := by
        intro s'
        refine sum_congr rfl fun B hB => ?_
        by_cases hn : B.Nonempty ∧ (A \ B).Nonempty
        · simp only [G, if_pos hn]
        simp only [G, if_neg hn, Pi.zero_apply]
        have hB' := mem_powerset.1 hB
        rcases not_and_or.1 hn with h | h
        · rw [not_nonempty_iff_eq_empty.1 h, sdiff_empty, big A (Subset.refl _)]
          · simp
          · have : A.card = k + 1 + (k + 1) := by omega
            omega
        · rw [not_nonempty_iff_eq_empty.1 h, h0]
          simp [δ, htne.ne_empty]
      have lin : bd w u = ∑ B ∈ A.powerset, bd (φ B) u * φ (A \ B) t := by
        simp only [bd, expand, sum_mul]
        rw [sum_comm]
      rw [lin, Pi.zero_apply]
      have faces : ∀ B ∈ A.powerset, bd (φ B) u * φ (A \ B) t
          = ∑ b ∈ B, φ (B.erase b) u * φ (A \ B) t := by
        intro B hB
        rcases B.eq_empty_or_nonempty with e | e
        · rw [e, h0, bdδ]; simp
        · rw [hbd B (mem_powerset.1 hB) e, Finset.sum_apply, sum_mul]
      have move : (∑ B ∈ A.powerset, ∑ b ∈ B, φ (B.erase b) u * φ (A \ B) t)
          = ∑ B1 ∈ A.powerset, ∑ c ∈ A \ B1, φ B1 u * φ ((A \ B1).erase c) t := by
        rw [sum_sigma', sum_sigma']
        refine sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨B0, b⟩ h
          simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
          exact ⟨(erase_subset _ _).trans h.1, h.1 h.2, notMem_erase _ _⟩
        · rintro ⟨B1, c⟩ h
          simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
          exact ⟨insert_subset h.2.1 h.1, mem_insert_self _ _⟩
        · rintro ⟨B0, b⟩ h
          simp only [mem_sigma] at h
          simp only [insert_erase h.2]
        · rintro ⟨B1, c⟩ h
          simp only [mem_sigma, mem_sdiff] at h
          simp only [erase_insert h.2.2]
        · rintro ⟨B0, b⟩ h
          simp only [mem_sigma, mem_powerset] at h
          have : (A \ B0.erase b).erase b = A \ B0 := by
            ext y
            by_cases hy : y = b
            · subst hy; simp [h.2]
            · simp [hy]
          rw [this]
      rw [sum_congr rfl faces, move]
      refine sum_eq_zero fun B1 hB1 => ?_
      have hB1' := mem_powerset.1 hB1
      by_cases h1 : φ B1 u = 0
      · exact sum_eq_zero fun c _ => by rw [h1, zero_mul]
      have d1 := hdeg B1 hB1' u h1
      have c1 := card_sdiff_add_card_eq_card hB1'
      have c2 : (A \ B1).card = k + 2 := by omega
      have c3 : (A \ B1).Nonempty := card_pos.1 (by omega)
      have : bd (φ (A \ B1)) t = ∑ c ∈ A \ B1, φ ((A \ B1).erase c) t := by
        rw [hbd _ sdiff_subset c3, Finset.sum_apply]
      rw [← mul_sum, ← this, big _ sdiff_subset (by omega)]
      simp [bd]
    obtain ⟨d, hd, hbdd⟩ := ac A Ane w wsupp wcyc
    have w0 : ∀ s', s'.card = k + 1 → w s' = 0 := by
      intro s' hs'
      rw [← hbdd]
      refine sum_eq_zero fun x hx => ?_
      by_contra h
      have := helly _ (hd _ h).2
      rw [card_insert_of_notMem (mem_sdiff.1 hx).2] at this
      omega
    exact hne (w0 s (half s _ (mem_powerset.1 hB₀) hB₀ne).1)
  -- descent
  have delE : ∀ j, Del (Ech j) := by
    intro j s t h
    by_cases hj : j + 1 < l.length
    swap
    · simp only [Ech, dif_neg hj, Pi.zero_apply, ne_eq, not_true] at h
    simp only [Ech, dif_pos hj, Finset.sum_apply] at h
    obtain ⟨B0, hB0, h'⟩ := exists_ne_zero_of_sum_ne_zero h
    have hB0' := mem_powerset.1 hB0
    obtain ⟨e1, n1⟩ := Psucc (j + 1) hj
    have z0 : l[j+1] ∉ B0 := fun c => n1 (hB0' c)
    have e2 : P (j+1) \ B0 = P (j+2) \ insert l[j+1] B0 := by
      rw [e1, insert_sdiff_insert, sdiff_insert_of_notMem n1]
    rw [e2] at h'
    refine delG _ _ ?_ (sdiff_subset_sdiff (PA _) (Subset.refl _)) s t h'
    refine insert_subset ?_ (hB0'.trans (PA _))
    rw [← hlA]; exact List.mem_toFinset.2 (List.getElem_mem _)
  have down : ∀ m j, j + m = 2 * k → ∃ Y, Del Y ∧
      (Ech j + bd2 Y) + swp (Ech j + bd2 Y) = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have : j = 2 * k := by omega
      subst this
      refine ⟨0, fun s t h => absurd rfl h, ?_⟩
      have : bd2 (0 : Chain2 α) = 0 := by
        funext s t; simp [bd2, bd]
      rw [this, add_zero]; exact top
    | succ m ih =>
      intro j hj
      obtain ⟨Y, hY, hinv⟩ := ih (j + 1) (by omega)
      have delsum : Del (Ech (j+1) + bd2 Y) := by
        intro s t h
        by_cases h1 : Ech (j+1) s t = 0
        · exact hY.bd2 s t (by simpa [h1] using h)
        · exact delE _ s t h1
      obtain ⟨F, hF, e⟩ := norm_of_inv delsum hinv
      refine ⟨F, hF, ?_⟩
      have h1 := congrArg bd2 e
      rw [bd2_add, bd2_bd2, add_zero, bd2_add, bd2_swp, key j (by omega)] at h1
      funext s t
      have h2 := congrFun (congrFun h1 s) t
      simp only [Pi.add_apply, swp] at h2 ⊢
      have alg : ∀ a b c d : ZMod 2, a + b = c + d → a + c + (b + d) = 0 := by decide
      exact alg _ _ _ _ h2
  obtain ⟨Y, hY, hinv⟩ := down (2 * k) 0 (by omega)
  have delsum : Del (Ech 0 + bd2 Y) := by
    intro s t h
    by_cases h1 : Ech 0 s t = 0
    · exact hY.bd2 s t (by simpa [h1] using h)
    · exact delE _ s t h1
  obtain ⟨F, _, e⟩ := norm_of_inv delsum hinv
  have h1 := congrArg aug e
  have addaug : ∀ c d : Chain2 α, aug (c + d) = aug c + aug d := by
    intro c d; simp [aug, sum_add_distrib]
  rw [addaug, aug_bd2, add_zero, aug_norm] at h1
  -- but `E 0` is a single pair of vertices
  have l1 : 1 < l.length := by omega
  obtain ⟨e1, n1⟩ := Psucc 0 (by omega)
  have P0 : P 0 = ∅ := by simp [P]
  set a := l[0]
  set b := l[1]
  have P1 : P 1 = {a} := by rw [e1, P0]; rfl
  have ab : b ∉ ({a} : Finset α) := P1 ▸ (Psucc 1 l1).2
  have aA : a ∈ A := by rw [← hlA]; exact List.mem_toFinset.2 (List.getElem_mem _)
  have bA : b ∈ A := by rw [← hlA]; exact List.mem_toFinset.2 (List.getElem_mem _)
  have E0 : Ech 0 = G {b} {a} := by
    have : Ech 0 = ∑ B0 ∈ ({a} : Finset α).powerset, G (insert b B0) ({a} \ B0) := by
      simp only [Ech, dif_pos (show 0 + 1 < l.length from l1), ← P1]
      rfl
    have ps : ({a} : Finset α).powerset = {∅, {a}} := by
      ext x; rw [mem_powerset, mem_insert, mem_singleton, subset_singleton_iff]
    rw [this, ps, sum_pair (singleton_ne_empty a).symm]
    have z : G (insert b {a}) ({a} \ {a}) = 0 := by
      refine if_neg fun h => ?_
      simp at h
    rw [z, add_zero]; rfl
  have one : ∀ x ∈ A, ∑ y : α, φ {x} {y} = 1 := by
    intro x hx
    have h2 := congrFun (hbd {x} (singleton_subset_iff.2 hx) (singleton_nonempty x)) ∅
    rw [sum_singleton, erase_singleton, h0] at h2
    simpa [bd, δ] using h2
  have : aug (Ech 0) = 1 := by
    rw [E0]
    have : G {b} {a} = fun s t => φ {b} s * φ {a} t :=
      if_pos ⟨singleton_nonempty _, singleton_nonempty _⟩
    rw [this]
    simp only [aug]
    rw [← sum_mul_sum, one a aA, one b bA, mul_one]
  rw [this] at h1
  exact one_ne_zero h1

/-- **The Radon number of a finite convex geometry is at most twice its Helly number.**
If no free set has more than `h` points, every set `A` of at least `2h` points of a convex geometry
on a nonempty finite ground set splits into two nonempty parts whose convex hulls meet. -/
theorem radon_le_two_mul_helly [Nonempty α] {K : Finset (Finset α)} (hK : IsGeometry univ K) (h : ℕ)
    (helly : ∀ F, Free K F → F.card ≤ h) (A : Finset α) (hA : 2 * h ≤ A.card) :
    ∃ B ⊆ A, B.Nonempty ∧ (A \ B).Nonempty ∧ (hull K B ∩ hull K (A \ B)).Nonempty := by
  have hpos : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    swap
    · exact h0
    exfalso
    have hfe : Free K ∅ := fun G hG => by rw [subset_empty.1 hG]; exact hK.empty_mem
    let δ : Chain α := fun s => if s = ∅ then 1 else 0
    obtain ⟨d, hd, hbd⟩ := acyclic hK univ_nonempty δ (by
        intro s hs
        simp only [δ, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs
        subst hs; exact ⟨empty_subset _, hfe⟩)
      (by funext s; exact sum_eq_zero fun x _ => if_neg (insert_ne_empty _ _))
    have h1 := congrFun hbd ∅
    simp only [bd, δ, if_true] at h1
    obtain ⟨x, hx, h2⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    have := helly _ (hd _ h2).2
    rw [card_insert_of_notMem (notMem_empty _)] at this
    omega
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  obtain ⟨A', hA', hc⟩ := exists_subset_card_eq (show 2 * k + 2 ≤ A.card by omega)
  obtain ⟨B, hB, h1, h2, x, hx⟩ := radon_core hK k helly A' hc
  refine ⟨B, hB.trans hA', h1, h2.mono (sdiff_subset_sdiff hA' (Subset.refl _)), x, ?_⟩
  rw [mem_inter] at hx ⊢
  exact ⟨hx.1, hull_mono K (sdiff_subset_sdiff hA' (Subset.refl _)) hx.2⟩

end RadonGeometry

namespace RadonGeometry
namespace Sharp
open Finset

/-- Meets of at most `t` of `2t+1` generators, plus a bottom element (`univ`). -/
abbrev Pt (t : ℕ) := {I : Finset (Fin (2*t+1)) // (I.Nonempty ∧ I.card ≤ t) ∨ I = univ}

variable {t : ℕ}

def meet (x y : Pt t) : Pt t :=
  if h : (x.1 ∪ y.1).card ≤ t then ⟨x.1 ∪ y.1, Or.inl ⟨by
    rcases x.2 with hx | hx
    · exact hx.1.mono subset_union_left
    · rw [hx]; exact univ_nonempty.mono subset_union_left, h⟩⟩
  else ⟨univ, Or.inr rfl⟩

lemma subset_meet (x y : Pt t) : x.1 ∪ y.1 ⊆ (meet x y).1 := by
  unfold meet; split_ifs
  · exact Subset.refl _
  · exact subset_univ _

/-- The subsemilattices. -/
def K (t : ℕ) : Finset (Finset (Pt t)) :=
  univ.filter fun C => ∀ x ∈ C, ∀ y ∈ C, meet x y ∈ C

lemma mem_K {C : Finset (Pt t)} : C ∈ K t ↔ ∀ x ∈ C, ∀ y ∈ C, meet x y ∈ C := by simp [K]

lemma meet_self (x : Pt t) : meet x x = x := by
  apply Subtype.ext
  unfold meet; split_ifs with h
  · exact union_self _
  · rcases x.2 with hx | hx
    · rw [union_self] at h; exact absurd hx.2 h
    · exact hx.symm

lemma meet_comm (x y : Pt t) : meet x y = meet y x := by
  apply Subtype.ext
  unfold meet
  have e : x.1 ∪ y.1 = y.1 ∪ x.1 := union_comm _ _
  by_cases h : (x.1 ∪ y.1).card ≤ t
  · rw [dif_pos h, dif_pos (e ▸ h)]; exact e
  · rw [dif_neg h, dif_neg (e ▸ h)]

theorem isGeometry (t : ℕ) : IsGeometry univ (K t) where
  empty_mem := by simp [mem_K]
  ground_mem := by simp [mem_K]
  subset_ground := fun _ _ => subset_univ _
  inter_mem := fun C hC D hD => by
    rw [mem_K] at hC hD ⊢
    intro x hx y hy
    rw [mem_inter] at hx hy ⊢
    exact ⟨hC x hx.1 y hy.1, hD x hx.2 y hy.2⟩
  extend := fun C hC hne => by
    have hne' : (univ \ C).Nonempty := by
      rw [sdiff_nonempty]; exact fun h => hne (eq_univ_iff_forall.2 fun x => h (mem_univ x))
    obtain ⟨x, hx, hmax⟩ := exists_max_image _ (fun x : Pt t => x.1.card) hne'
    have hxC : x ∉ C := (mem_sdiff.1 hx).2
    have key : ∀ y ∈ C, meet x y ∈ insert x C := by
      intro y _
      by_cases h : meet x y ∈ C
      · exact mem_insert_of_mem h
      have h1 := hmax _ (mem_sdiff.2 ⟨mem_univ _, h⟩)
      have h2 : x.1 ⊆ (meet x y).1 := subset_union_left.trans (subset_meet x y)
      have : meet x y = x := Subtype.ext (eq_of_subset_of_card_le h2 h1).symm
      rw [this]; exact mem_insert_self _ _
    refine ⟨x, mem_univ _, hxC, ?_⟩
    rw [mem_K] at hC ⊢
    intro a ha b hb
    rcases mem_insert.1 ha with e1 | ha <;> rcases mem_insert.1 hb with e2 | hb
    · rw [e1, e2, meet_self]; exact mem_insert_self _ _
    · rw [e1]; exact key b hb
    · rw [e2, meet_comm]; exact key a ha
    · exact mem_insert_of_mem (hC a ha b hb)

/-- Every free set has at most `t+1` points. -/
theorem free_card_le (F : Finset (Pt t)) (hF : Free (K t) F) : F.card ≤ t + 1 := by
  have chain : ∀ x ∈ F, ∀ y ∈ F, x.1.card = y.1.card → x = y := by
    intro x hx y hy hc
    have h2 := hF {x, y} (insert_subset hx (singleton_subset_iff.2 hy))
    rw [mem_K] at h2
    have h3 := h2 x (mem_insert_self _ _) y (mem_insert_of_mem (mem_singleton_self _))
    have h4 := subset_meet x y
    rcases mem_insert.1 h3 with e | e
    · rw [e] at h4
      exact Subtype.ext (eq_of_subset_of_card_le (subset_union_right.trans h4) hc.le).symm
    · rw [mem_singleton] at e
      rw [e] at h4
      exact Subtype.ext (eq_of_subset_of_card_le (subset_union_left.trans h4) hc.ge)
  calc F.card = (F.image fun x => x.1.card).card :=
        (card_image_of_injOn fun x hx y hy h => chain x hx y hy h).symm
    _ ≤ (insert (2*t+1) (Icc 1 t)).card := by
        refine card_le_card fun n hn => ?_
        obtain ⟨x, _, rfl⟩ := mem_image.1 hn
        rcases x.2 with h | h
        · exact mem_insert_of_mem (mem_Icc.2 ⟨h.1.card_pos, h.2⟩)
        · rw [h, card_univ, Fintype.card_fin]; exact mem_insert_self _ _
    _ ≤ t + 1 := by
        refine (card_insert_le _ _).trans ?_
        simp

/-- The generators. -/
def gen (ht : 1 ≤ t) (i : Fin (2*t+1)) : Pt t :=
  ⟨{i}, Or.inl ⟨singleton_nonempty _, by simpa using ht⟩⟩

/-- No splitting of the `2t+1` generators has meeting hulls. -/
theorem generators_independent (ht : 1 ≤ t) (S T : Finset (Fin (2*t+1))) (hd : Disjoint S T)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    hull (K t) (S.image (gen ht)) ∩ hull (K t) (T.image (gen ht)) = ∅ := by
  have bound : ∀ S : Finset (Fin (2*t+1)), ∀ x ∈ hull (K t) (S.image (gen ht)),
      (x.1 ⊆ S) ∨ (x.1 = univ ∧ t < S.card) := by
    intro S x hx
    let C : Finset (Pt t) := univ.filter fun x => x.1 ⊆ S ∨ (x.1 = univ ∧ t < S.card)
    have hC : C ∈ K t := by
      rw [mem_K]
      intro a ha b hb
      simp only [C, mem_filter, mem_univ, true_and] at ha hb ⊢
      have big : ∀ c : Pt t, (c.1 = univ ∧ t < S.card) → (meet a b).1 = univ →
          (meet a b).1 ⊆ S ∨ ((meet a b).1 = univ ∧ t < S.card) :=
        fun _ h e => Or.inr ⟨e, h.2⟩
      have top : ∀ c : Pt t, c.1 = univ → c.1 ⊆ (meet a b).1 → (meet a b).1 = univ :=
        fun c e h => by rw [e] at h; exact univ_subset_iff.1 h
      rcases ha with ha | ha
      swap
      · exact big a ha (top a ha.1 (subset_union_left.trans (subset_meet a b)))
      rcases hb with hb | hb
      swap
      · exact big b hb (top b hb.1 (subset_union_right.trans (subset_meet a b)))
      unfold meet
      split_ifs with h
      · exact Or.inl (union_subset ha hb)
      · exact Or.inr ⟨rfl, lt_of_lt_of_le (not_le.1 h) (card_le_card (union_subset ha hb))⟩
    have hsub : S.image (gen ht) ⊆ C := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      simp [C, gen, hi]
    simp only [hull, mem_filter, mem_univ, true_and] at hx
    have := hx C hC hsub
    simpa [C] using this
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_inter] at hx
  have h1 := bound S x hx.1
  have h2 := bound T x hx.2
  have tot : S.card + T.card ≤ 2*t+1 := by
    rw [← card_union_of_disjoint hd]
    simpa using card_le_univ (S ∪ T)
  have ne : x.1.Nonempty := by
    rcases x.2 with h | h
    · exact h.1
    · rw [h]; exact univ_nonempty
  have nofull : ∀ U V : Finset (Fin (2*t+1)), Disjoint U V → U.Nonempty → x.1 = univ →
      x.1 ⊆ V → False := by
    intro U V h hU e hV
    obtain ⟨i, hi⟩ := hU
    exact disjoint_left.1 h hi (hV (by rw [e]; exact mem_univ i))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨i, hi⟩ := ne
    exact disjoint_left.1 hd (h1 hi) (h2 hi)
  · exact nofull T S hd.symm hT h2.1 h1
  · exact nofull S T hd hS h1.1 h2
  · omega

/-- The examples attain the bound, in one statement: for `1 ≤ t` this is a convex
geometry with a free set of `t+1` points, none larger, and `2t+1` points with no
Radon partition. -/
theorem helly_exact (t : ℕ) (ht : 1 ≤ t) :
    IsGeometry univ (K t) ∧ (∃ F, Free (K t) F ∧ F.card = t + 1) ∧
    (∀ F, Free (K t) F → F.card ≤ t + 1) ∧
    ∃ A : Finset (Pt t), A.card = 2 * t + 1 ∧ ∀ B ⊆ A, B.Nonempty → (A \ B).Nonempty →
      hull (K t) B ∩ hull (K t) (A \ B) = ∅ := by
  have inj : Function.Injective (gen (t := t) ht) := fun i j h =>
    singleton_injective (Subtype.ext_iff.1 h)
  have indep : ∃ A : Finset (Pt t), A.card = 2 * t + 1 ∧ ∀ B ⊆ A, B.Nonempty →
      (A \ B).Nonempty → hull (K t) B ∩ hull (K t) (A \ B) = ∅ := by
    refine ⟨univ.image (gen ht), by rw [card_image_of_injective _ inj]; simp, ?_⟩
    intro B hB h1 h2
    obtain ⟨S, _, rfl⟩ := subset_image_iff.1 hB
    rw [← image_sdiff _ _ inj] at h2 ⊢
    exact generators_independent ht S (univ \ S) disjoint_sdiff
      (image_nonempty.1 h1) (image_nonempty.1 h2)
  refine ⟨isGeometry t, ?_, free_card_le, indep⟩
  by_contra hno
  have : Nonempty (Pt t) := ⟨gen ht 0⟩
  have small : ∀ F, Free (K t) F → F.card ≤ t := by
    intro F hF
    have h1 := free_card_le F hF
    by_contra h2
    exact hno ⟨F, hF, by omega⟩
  obtain ⟨A, hA, hind⟩ := indep
  obtain ⟨B, hB, h1, h2, h3⟩ := radon_le_two_mul_helly (isGeometry t) t small A (by omega)
  rw [hind B hB h1 h2] at h3
  exact not_nonempty_empty h3

end Sharp
end RadonGeometry

#print axioms RadonGeometry.Sharp.generators_independent
#print axioms RadonGeometry.Sharp.free_card_le
#print axioms RadonGeometry.Sharp.isGeometry
#print axioms RadonGeometry.radon_le_two_mul_helly
