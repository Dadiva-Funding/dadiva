import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Critical mass: from "can be funded" to "is funded in every equilibrium"

A project costs `K`. Each person either supports it, paying `d`, or does not. With `m` supporters a
funding rule raises `Φ m`, and the project goes ahead iff `K ≤ Φ m`. For the rules here this means
`M ≤ m` for a *critical mass* `M`. If the project goes ahead person `i` gains `b i`, supporter or
not. If it does not, supporters get their money back plus a refund bonus `e`.

* `exists_funded_iff`: some equilibrium funds the project iff at least `M` people have `d ≤ b i`.
* `empty_isEq_iff`: without the bonus "nobody supports" is an equilibrium iff `2 ≤ M`, or nobody
  would support alone.
* `forall_funded_iff`: with any bonus `e > 0`, *every* equilibrium funds the project iff at least `M`
  people have `d < b i`.
* `card_eq_of_funded`: an equilibrium that funds the project has exactly `M` supporters, so in the
  cases above the bonus is never paid.
* `forall_funded_quadratic_iff`: with quadratic funding the condition is `K ≤ w ^ 2 * d`, where `w`
  is the number of people with `d < b i`. Without a match it is `K ≤ w * d`.
* `sybil_gain`: a project owner who invents `m` supporters gains `m (m - 1) d`.

Refund bonuses are due to Tabarrok (1998) and Zubrickas (2014), quadratic funding to Buterin, Hitzig
and Weyl (2019). Pure strategies, complete information, one project and a fixed pledge `d`.
-/

open Finset

namespace MassaCritica

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Payoff of `i` when `S` is the set of supporters. -/
def payoff (b : ι → ℝ) (d e : ℝ) (M : ℕ) (S : Finset ι) (i : ι) : ℝ :=
  if M ≤ S.card then (if i ∈ S then b i - d else b i) else (if i ∈ S then e else 0)

/-- Nash equilibrium in pure strategies: no supporter gains by leaving, nobody else by joining. -/
def IsEq (b : ι → ℝ) (d e : ℝ) (M : ℕ) (S : Finset ι) : Prop :=
  (∀ i ∈ S, payoff b d e M (S.erase i) i ≤ payoff b d e M S i) ∧
    ∀ i ∉ S, payoff b d e M (insert i S) i ≤ payoff b d e M S i

variable {b : ι → ℝ} {d e : ℝ} {M : ℕ} {S : Finset ι}

omit [Fintype ι] in
/-- If the project goes ahead in equilibrium, there is no supporter to spare. -/
theorem card_eq_of_funded (hd : 0 < d) (hM : 1 ≤ M) (h : IsEq b d e M S) (hS : M ≤ S.card) :
    S.card = M := by
  by_contra hne
  obtain ⟨i, hi⟩ := card_pos.1 (hM.trans hS)
  have h1 := h.1 i hi
  have hc : M ≤ (S.erase i).card := by rw [card_erase_of_mem hi]; omega
  simp only [payoff, if_pos hc, if_pos hS, if_pos hi, notMem_erase, if_false] at h1
  linarith

/-- **Possible.** Some equilibrium funds the project iff `M` people would rather pay than lose it. -/
theorem exists_funded_iff (hd : 0 < d) (hM : 1 ≤ M) :
    (∃ S, IsEq b d e M S ∧ M ≤ S.card) ↔ M ≤ (univ.filter fun i => d ≤ b i).card := by
  constructor
  · rintro ⟨S, h, hS⟩
    have hc := card_eq_of_funded hd hM h hS
    rw [← hc]
    refine card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, ?_⟩
    have h1 := h.1 i hi
    have hn : ¬ M ≤ (S.erase i).card := by
      have := card_pos.2 ⟨i, hi⟩
      rw [card_erase_of_mem hi]; omega
    simp only [payoff, if_neg hn, if_pos hS, if_pos hi, notMem_erase, if_false] at h1
    linarith
  · intro h
    obtain ⟨S, hsub, hc⟩ := exists_subset_card_eq h
    refine ⟨S, ⟨fun i hi => ?_, fun i hi => ?_⟩, hc.ge⟩
    · have hn : ¬ M ≤ (S.erase i).card := by
        have := card_pos.2 ⟨i, hi⟩
        rw [card_erase_of_mem hi]; omega
      simp only [payoff, if_neg hn, if_pos hc.ge, if_pos hi, notMem_erase, if_false]
      linarith [(mem_filter.1 (hsub hi)).2]
    · have hj : M ≤ (insert i S).card := by rw [card_insert_of_notMem hi]; omega
      simp only [payoff, if_pos hj, if_pos hc.ge, if_neg hi, mem_insert_self, if_true]
      linarith

omit [Fintype ι] in
/-- **The trap.** Without a bonus "nobody supports" is an equilibrium as soon as one supporter is
not enough. -/
theorem empty_isEq_iff (hM : 1 ≤ M) : IsEq b d 0 M ∅ ↔ 2 ≤ M ∨ ∀ i, b i ≤ d := by
  have h0 : ¬ M ≤ (∅ : Finset ι).card := by rw [card_empty]; omega
  constructor
  · intro h
    by_cases h2 : 2 ≤ M
    · exact Or.inl h2
    · refine Or.inr fun i => ?_
      have h1 := h.2 i (notMem_empty i)
      have hj : M ≤ (insert i (∅ : Finset ι)).card := by
        rw [card_insert_of_notMem (notMem_empty i), card_empty]; omega
      simp only [payoff, if_pos hj, if_neg h0, mem_insert_self, if_true, notMem_empty,
        if_false] at h1
      linarith
  · intro h
    refine ⟨fun i hi => absurd hi (notMem_empty i), fun i _ => ?_⟩
    by_cases hj : M ≤ (insert i (∅ : Finset ι)).card
    · have hb : b i ≤ d := by
        rcases h with h | h
        · rw [card_insert_of_notMem (notMem_empty i), card_empty] at hj; omega
        · exact h i
      simp only [payoff, if_pos hj, if_neg h0, mem_insert_self, if_true, notMem_empty, if_false]
      linarith
    · simp only [payoff, if_neg hj, if_neg h0, mem_insert_self, if_true, notMem_empty, if_false]
      exact le_rfl

/-- **Guaranteed.** With any refund bonus `e > 0`, every equilibrium funds the project iff `M` people
strictly prefer paying to losing it. -/
theorem forall_funded_iff (he : 0 < e) (hM : 1 ≤ M) :
    (∀ S, IsEq b d e M S → M ≤ S.card) ↔ M ≤ (univ.filter fun i => d < b i).card := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    set W := univ.filter fun i => d < b i with hW
    -- an equilibrium that fails: all the willing, and too few others
    obtain ⟨S, hWS, hSc, hfull⟩ : ∃ S : Finset ι, W ⊆ S ∧ S.card < M ∧
        (S = univ ∨ S.card + 1 = M) := by
      rcases Nat.lt_or_ge (Fintype.card ι) M with hn | hn
      · exact ⟨univ, subset_univ _, by rwa [card_univ], Or.inl rfl⟩
      · obtain ⟨S, h1, -, h3⟩ := exists_subsuperset_card_eq (n := M - 1) (subset_univ W)
          (by omega) (by rw [card_univ]; omega)
        exact ⟨S, h1, by omega, Or.inr (by omega)⟩
    refine absurd (h S ⟨fun i hi => ?_, fun i hi => ?_⟩) (by omega)
    · have hn : ¬ M ≤ (S.erase i).card := by
        have := card_le_card (erase_subset i S); omega
      simp only [payoff, if_neg hn, if_neg (not_le.2 hSc), if_pos hi, notMem_erase, if_false]
      exact he.le
    · rcases hfull with rfl | hc
      · exact absurd (mem_univ i) hi
      · have hj : M ≤ (insert i S).card := by rw [card_insert_of_notMem hi]; omega
        have hb : b i ≤ d := by
          by_contra hcon
          exact hi (hWS (mem_filter.2 ⟨mem_univ i, not_le.1 hcon⟩))
        simp only [payoff, if_pos hj, if_neg (not_le.2 hSc), mem_insert_self, if_true, if_neg hi]
        linarith
  · intro h S hS
    by_contra hlt
    push_neg at hlt
    -- some willing person is out, and gains by joining: the project or the bonus
    obtain ⟨i, hiW, hi⟩ := exists_mem_notMem_of_card_lt_card (hlt.trans_le h)
    have h1 := hS.2 i hi
    have hb := (mem_filter.1 hiW).2
    by_cases hj : M ≤ (insert i S).card
    · simp only [payoff, if_pos hj, if_neg (not_le.2 hlt), mem_insert_self, if_true, if_neg hi] at h1
      linarith
    · simp only [payoff, if_neg hj, if_neg (not_le.2 hlt), mem_insert_self, if_true, if_neg hi] at h1
      linarith

/-! ### Critical mass of a funding rule -/

/-- Quadratic funding of `m` equal pledges: the square of the sum of the square roots. -/
theorem quadratic_equal_pledges (hd : 0 ≤ d) (m : ℕ) :
    (∑ _i ∈ range m, √d) ^ 2 = (m : ℝ) ^ 2 * d := by
  rw [sum_const, card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hd]

/-- Critical mass without a match. -/
noncomputable def plainMass (K d : ℝ) : ℕ := ⌈K / d⌉₊

/-- Critical mass under quadratic funding. -/
noncomputable def quadraticMass (K d : ℝ) : ℕ := ⌈√(K / d)⌉₊

theorem plainMass_le_iff {K : ℝ} (hd : 0 < d) (m : ℕ) : plainMass K d ≤ m ↔ K ≤ m * d := by
  rw [plainMass, Nat.ceil_le, div_le_iff₀ hd]

theorem quadraticMass_le_iff {K : ℝ} (hd : 0 < d) (m : ℕ) :
    quadraticMass K d ≤ m ↔ K ≤ (m : ℝ) ^ 2 * d := by
  rw [quadraticMass, Nat.ceil_le, Real.sqrt_le_left (Nat.cast_nonneg m), div_le_iff₀ hd]

theorem quadraticMass_pos {K : ℝ} (hK : 0 < K) (hd : 0 < d) : 1 ≤ quadraticMass K d :=
  Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.sqrt_pos.2 (div_pos hK hd))).ne'

theorem plainMass_pos {K : ℝ} (hK : 0 < K) (hd : 0 < d) : 1 ≤ plainMass K d :=
  Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hK hd)).ne'

/-- Quadratic funding never needs more supporters. -/
theorem quadraticMass_le_plainMass {K : ℝ} (hK : 0 < K) (hd : 0 < d) :
    quadraticMass K d ≤ plainMass K d := by
  have h1 := (plainMass_le_iff (K := K) hd _).1 le_rfl
  have h2 : (1 : ℝ) ≤ plainMass K d := by exact_mod_cast plainMass_pos hK hd
  rw [quadraticMass_le_iff hd]
  nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg (zero_le_one.trans h2) hd.le)]

/-- **Quadratic funding with a refund bonus.** Every equilibrium funds the project iff
`K ≤ w ^ 2 * d`, where `w` people strictly prefer paying to losing it. -/
theorem forall_funded_quadratic_iff {K : ℝ} (hK : 0 < K) (hd : 0 < d) (he : 0 < e) :
    (∀ S, IsEq b d e (quadraticMass K d) S → K ≤ (S.card : ℝ) ^ 2 * d) ↔
      K ≤ ((univ.filter fun i => d < b i).card : ℝ) ^ 2 * d := by
  simp only [← quadraticMass_le_iff hd]
  exact forall_funded_iff he (quadraticMass_pos hK hd)

/-- The same without a match: `K ≤ w * d`. -/
theorem forall_funded_plain_iff {K : ℝ} (hK : 0 < K) (hd : 0 < d) (he : 0 < e) :
    (∀ S, IsEq b d e (plainMass K d) S → K ≤ S.card * d) ↔
      K ≤ (univ.filter fun i => d < b i).card * d := by
  simp only [← plainMass_le_iff hd]
  exact forall_funded_iff he (plainMass_pos hK hd)

/-- **The weak spot.** A project owner who pledges to it from `m` invented identities pays `m d` and
receives `m ^ 2 d`: a gain as soon as `m ≥ 2`. -/
theorem sybil_gain (hd : 0 < d) {m : ℕ} (hm : 2 ≤ m) :
    (∑ _i ∈ range m, √d) ^ 2 - m * d = m * (m - 1) * d ∧ 0 < (m : ℝ) * (m - 1) * d := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by rw [quadratic_equal_pledges hd.le]; ring, ?_⟩
  exact mul_pos (mul_pos (by linarith) (by linarith)) hd

/-! ### Example: a project that costs 900, pledges of 10, twelve willing people among fifty -/

/-- With quadratic funding and any bonus the project is funded in every equilibrium. -/
example {b : Fin 50 → ℝ} (hw : (univ.filter fun i => (10 : ℝ) < b i).card = 12) (he : 0 < e) :
    ∀ S, IsEq b 10 e (quadraticMass 900 10) S → 900 ≤ (S.card : ℝ) ^ 2 * 10 :=
  (forall_funded_quadratic_iff (by norm_num) (by norm_num) he).2 (by rw [hw]; norm_num)

/-- Without a match some equilibrium leaves it unfunded. -/
example {b : Fin 50 → ℝ} (hw : (univ.filter fun i => (10 : ℝ) < b i).card = 12) (he : 0 < e) :
    ¬ ∀ S, IsEq b 10 e (plainMass 900 10) S → (900 : ℝ) ≤ S.card * 10 := fun h => by
  have := (forall_funded_plain_iff (by norm_num) (by norm_num) he).1 h
  rw [hw] at this; norm_num at this

end MassaCritica
