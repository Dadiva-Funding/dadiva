import MassaCritica
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A funding round with several projects and a limited matching fund

First part: what quadratic funding does when a *fixed* fund is shared between projects.

* `top_share`: any group of the most supported projects gets at least the share it would get if the
  fund were split by number of supporters.
* `loses_iff`: a project gets less than under that split iff its number of supporters is below the
  size-weighted average.

Second part: a round that reserves money instead of sharing it. Project `j` costs `K j`, needs `M j`
supporters, each pays `c` net of any tax credit, and the fund covers the rest. A person may support
any set of projects.

* `isRoundEq_iff`: an equilibrium of the round is an equilibrium of every project.
* `round_guarantee`: every equilibrium funds *every* project iff each has `M j` people who value it
  at more than `c`.
* `owed_le_reserve`, `solvent`: whatever people do, the fund never owes more than it reserved.
* `admitted_le`, `admitted_congr`: admitting the smallest reserves first never exceeds the fund, and
  no larger project can push a smaller one out.

Third part: what a successful campaign proves about value.

* `certified_value`: the total value of a funded project is at least `M * c`, the supporters' own
  money.
* `certificate_tight`: nothing more can be concluded. With a full tax credit, `c = 0`, it is nothing.
-/

open Finset

namespace MassaCritica

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Sharing a fixed fund -/

/-- **Quadratic funding favours the top.** If everyone in `T` has at least as many supporters as
everyone outside, `T` gets at least its share by number of supporters. -/
theorem top_share {m : κ → ℝ} (hm : ∀ j, 0 ≤ m j) {T : Finset κ}
    (hT : ∀ i ∈ T, ∀ j ∉ T, m j ≤ m i) :
    (∑ i ∈ T, m i) * ∑ j, m j ^ 2 ≤ (∑ i ∈ T, m i ^ 2) * ∑ j, m j := by
  rw [← sum_add_sum_compl T (fun j => m j ^ 2), ← sum_add_sum_compl T m]
  have h : (∑ i ∈ T, m i) * ∑ j ∈ Tᶜ, m j ^ 2 ≤ (∑ i ∈ T, m i ^ 2) * ∑ j ∈ Tᶜ, m j := by
    rw [sum_mul_sum, sum_mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have := hT i hi j (mem_compl.1 hj)
    nlinarith [mul_nonneg (mul_nonneg (hm i) (hm j)) (sub_nonneg.2 this)]
  nlinarith

omit [DecidableEq κ] in
/-- **Who loses.** A project gets less than its share by number of supporters iff it has fewer
supporters than the size-weighted average `∑ m ^ 2 / ∑ m`. -/
theorem loses_iff {m : κ → ℝ} (hm : ∀ j, 0 ≤ m j) {j : κ} (hj : 0 < m j) :
    m j ^ 2 / ∑ i, m i ^ 2 < m j / ∑ i, m i ↔ m j < (∑ i, m i ^ 2) / ∑ i, m i := by
  have h1 : 0 < ∑ i, m i := hj.trans_le (single_le_sum (fun i _ => hm i) (mem_univ j))
  have h2 : 0 < ∑ i, m i ^ 2 :=
    (pow_pos hj 2).trans_le (single_le_sum (f := fun i => m i ^ 2) (fun i _ => sq_nonneg _)
      (mem_univ j))
  rw [div_lt_div_iff₀ h2 h1, lt_div_iff₀ h1]
  constructor <;> intro h
  · by_contra hc; push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hj.le]
  · nlinarith [mul_lt_mul_of_pos_left h hj]

/-! ### The round as a game -/

/-- Payoff of `i` in the round: the sum over projects. -/
def roundPayoff (b : κ → ι → ℝ) (c e : ℝ) (M : κ → ℕ) (S : κ → Finset ι) (i : ι) : ℝ :=
  ∑ j, payoff (b j) c e (M j) (S j) i

/-- Person `i` switches to supporting exactly the projects in `T`. -/
def switch (S : κ → Finset ι) (i : ι) (T : Finset κ) (j : κ) : Finset ι :=
  if j ∈ T then insert i (S j) else (S j).erase i

/-- Nash equilibrium of the round: nobody gains by switching to any other set of projects. -/
def IsRoundEq (b : κ → ι → ℝ) (c e : ℝ) (M : κ → ℕ) (S : κ → Finset ι) : Prop :=
  ∀ i T, roundPayoff b c e M (switch S i T) i ≤ roundPayoff b c e M S i

variable {b : κ → ι → ℝ} {c e : ℝ} {M : κ → ℕ} {S : κ → Finset ι}

omit [Fintype ι] in
/-- The projects do not interfere with each other. -/
theorem isRoundEq_iff : IsRoundEq b c e M S ↔ ∀ j, IsEq (b j) c e (M j) (S j) := by
  constructor
  · intro h j
    -- `i` changes the choice on `j` only
    have key : ∀ i (A : Finset ι), (∃ T : Finset κ, switch S i T = Function.update S j A) →
        payoff (b j) c e (M j) A i ≤ payoff (b j) c e (M j) (S j) i := by
      rintro i A ⟨T, hT⟩
      have h1 := h i T
      rw [hT, roundPayoff, roundPayoff, ← add_sum_erase _ _ (mem_univ j),
        ← add_sum_erase _ _ (mem_univ j)] at h1
      have h2 : ∑ k ∈ univ.erase j, payoff (b k) c e (M k) (Function.update S j A k) i =
          ∑ k ∈ univ.erase j, payoff (b k) c e (M k) (S k) i :=
        sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
      rw [h2, Function.update_self] at h1
      linarith
    refine ⟨fun i hi => key i _ ⟨(univ.filter fun k => i ∈ S k).erase j, ?_⟩,
      fun i hi => key i _ ⟨insert j (univ.filter fun k => i ∈ S k), ?_⟩⟩
    · funext k
      by_cases hk : k = j
      · subst hk; simp [switch]
      · by_cases hik : i ∈ S k <;> simp [switch, hk, hik]
    · funext k
      by_cases hk : k = j
      · subst hk; simp [switch]
      · by_cases hik : i ∈ S k <;> simp [switch, hk, hik]
  · intro h i T
    refine sum_le_sum fun j _ => ?_
    unfold switch
    by_cases hi : i ∈ S j <;> split_ifs
    · rw [insert_eq_self.2 hi]
    · exact (h j).1 i hi
    · exact (h j).2 i hi
    · rw [erase_eq_of_notMem hi]

/-- A single project always has an equilibrium. -/
theorem exists_isEq {v : ι → ℝ} {m : ℕ} (hc : 0 < c) (he : 0 < e) (hm : 1 ≤ m) :
    ∃ A, IsEq v c e m A := by
  by_cases h : m ≤ (univ.filter fun i => c < v i).card
  · obtain ⟨A, hA, -⟩ := (exists_funded_iff (b := v) (e := e) hc hm).2
      (h.trans (card_le_card fun i hi =>
        mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.le⟩))
    exact ⟨A, hA⟩
  · by_contra hno
    push_neg at hno
    exact h ((forall_funded_iff he hm).1 fun A hA => absurd hA (hno A))

/-- **The guarantee.** Every equilibrium of the round funds every project iff each project has
enough people who value it at more than their own money `c`. -/
theorem round_guarantee (hc : 0 < c) (he : 0 < e) (hM : ∀ j, 1 ≤ M j) :
    (∀ S, IsRoundEq b c e M S → ∀ j, M j ≤ (S j).card) ↔
      ∀ j, M j ≤ (univ.filter fun i => c < b j i).card := by
  constructor
  · intro h j
    refine (forall_funded_iff he (hM j)).1 fun A hA => ?_
    choose F hF using fun k => exists_isEq (v := b k) hc he (hM k)
    have h1 := h (Function.update F j A) (isRoundEq_iff.2 fun k => ?_) j
    · rwa [Function.update_self] at h1
    · by_cases hk : k = j
      · subst hk; rwa [Function.update_self]
      · rw [Function.update_of_ne hk]; exact hF k
  · intro h S hS j
    exact (forall_funded_iff he (hM j)).2 (h j) _ (isRoundEq_iff.1 hS j)

/-! ### Solvency and admission -/

/-- What the fund owes a project with `n` supporters who pledge `d`: the rest of the cost if the
critical mass `m` is reached, the refund bonuses if not. -/
noncomputable def owed (K d e : ℝ) (m n : ℕ) : ℝ := if m ≤ n then max (K - n * d) 0 else n * e

/-- What the fund sets aside for the project. -/
noncomputable def reserve (K d e : ℝ) (m : ℕ) : ℝ := max (max (K - m * d) 0) ((m - 1 : ℕ) * e)

/-- The reserve covers the project whatever people do, false identities included. -/
theorem owed_le_reserve {K d : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (m n : ℕ) :
    owed K d e m n ≤ reserve K d e m := by
  unfold owed reserve
  split_ifs with h
  · refine le_max_of_le_left (max_le_max ?_ le_rfl)
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  · refine le_max_of_le_right (mul_le_mul_of_nonneg_right ?_ he)
    exact_mod_cast (by omega : n ≤ m - 1)

/-- Projects admitted when the smallest reserves go first. -/
noncomputable def admitted (R : κ → ℝ) (B : ℝ) : Finset κ :=
  univ.filter fun j => ∑ i ∈ univ.filter (fun i => R i ≤ R j), R i ≤ B

omit [DecidableEq κ] in
/-- The reserves of the admitted projects fit in the fund. -/
theorem admitted_le {R : κ → ℝ} {B : ℝ} (hR : ∀ j, 0 ≤ R j) (hB : 0 ≤ B) :
    ∑ j ∈ admitted R B, R j ≤ B := by
  rcases (admitted R B).eq_empty_or_nonempty with h | h
  · rwa [h, sum_empty]
  · obtain ⟨j, hj, hmax⟩ := exists_max_image _ R h
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hR i)
      (mem_filter.1 hj).2
    exact mem_filter.2 ⟨mem_univ i, hmax i hi⟩

omit [DecidableEq κ] in
/-- **Solvency.** Whatever the number of supporters of each project, the fund can pay. -/
theorem solvent {K d : κ → ℝ} {B : ℝ} (hd : ∀ j, 0 ≤ d j) (he : 0 ≤ e) (hB : 0 ≤ B) (n : κ → ℕ) :
    ∑ j ∈ admitted (fun j => reserve (K j) (d j) e (M j)) B, owed (K j) (d j) e (M j) (n j) ≤ B :=
  (sum_le_sum fun j _ => owed_le_reserve (hd j) he (M j) (n j)).trans
    (admitted_le (fun _ => le_max_of_le_left (le_max_right _ _)) hB)

omit [DecidableEq κ] in
/-- **The small are protected.** Admission of `j` depends only on projects with a reserve no larger
than its own: however the larger ones change, while still larger, `j` stays in. -/
theorem admitted_congr {R R' : κ → ℝ} {B : ℝ} {j : κ} (hj : R' j = R j)
    (h : ∀ i, R' i = R i ∨ R j < R i ∧ R j < R' i) : j ∈ admitted R B ↔ j ∈ admitted R' B := by
  have : ∑ i ∈ univ.filter (fun i => R i ≤ R j), R i =
      ∑ i ∈ univ.filter (fun i => R' i ≤ R' j), R' i := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases h i with h | ⟨h1, h2⟩
    · rw [h, hj]
    · rw [if_neg (not_le.2 h1), if_neg (by rw [hj]; exact not_le.2 h2)]
  simp only [admitted, mem_filter, mem_univ, true_and, this]

/-! ### What support proves about value -/

/-- **The signal is the supporters' own money.** A project funded in equilibrium is worth at least
`m * c` in total. -/
theorem certified_value {v : ι → ℝ} {m : ℕ} {A : Finset ι} (hv : ∀ i, 0 ≤ v i) (hc : 0 < c)
    (hm : 1 ≤ m) (h : IsEq v c e m A) (hA : m ≤ A.card) : m * c ≤ ∑ i, v i := by
  have hcard := (exists_funded_iff (e := e) hc hm).1 ⟨A, h, hA⟩
  calc (m : ℝ) * c ≤ (univ.filter fun i => c ≤ v i).card * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc.le
    _ = ∑ _i ∈ univ.filter (fun i => c ≤ v i), c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ univ.filter (fun i => c ≤ v i), v i := sum_le_sum fun i hi => (mem_filter.1 hi).2
    _ ≤ ∑ i, v i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hv i

/-- **Nothing more can be concluded.** Some project worth exactly `m * c` is funded in equilibrium.
With a full tax credit (`c = 0`) that is a project worth nothing. -/
theorem certificate_tight {m : ℕ} (hc : 0 ≤ c) (hm : 1 ≤ m) (hn : m ≤ Fintype.card ι) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = m * c ∧ ∃ A, IsEq v c e m A ∧ m ≤ A.card := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := m) (by rwa [card_univ])
  refine ⟨fun i => if i ∈ A then c else 0, fun i => by dsimp only; split_ifs <;> simp [hc], ?_, A,
    ⟨fun i hi => ?_, fun i hi => ?_⟩, hA.ge⟩
  · rw [sum_ite_mem, univ_inter, sum_const, hA, nsmul_eq_mul]
  · have hn : ¬ m ≤ (A.erase i).card := by rw [card_erase_of_mem hi]; omega
    simp only [payoff, if_neg hn, if_pos hA.ge, if_pos hi, notMem_erase, if_false, sub_self]
    exact le_rfl
  · have hj : m ≤ (insert i A).card := by rw [card_insert_of_notMem hi]; omega
    simp only [payoff, if_pos hj, if_pos hA.ge, if_neg hi, mem_insert_self, if_true]
    linarith

end MassaCritica
