import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Welfare
variable {r n : ℕ} {k d t v : ℝ}

/-- Net output available to a coalition after serving its imbalance. -/
def Beats (n : ℕ) (k d v : ℝ) : Prop :=
  ∃ q : Fin n → ℝ, ∑ i, q i = d ∧ v < -k * ∑ i, (q i)^2

theorem blockIff (hn : 0 < n) (hk : 0 ≤ k) :
    Beats n k d v ↔ (n : ℝ) * v + k * d^2 < 0 := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨q,hq,hv⟩
    have hs := sum_nonneg (s := univ) (fun i _ => sq_nonneg ((n : ℝ) * q i - d))
    simp_rw [show ∀ i, ((n : ℝ) * q i - d)^2 =
      (n : ℝ)^2 * (q i)^2 - (2 * n * d) * q i + d^2 from fun i => by ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, hq, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    have h : d^2 ≤ n * ∑ i, (q i)^2 := by
      apply le_of_mul_le_mul_left _ np
      linarith
    linarith [mul_le_mul_of_nonneg_left h hk, mul_lt_mul_of_pos_left hv np]
  · intro h
    refine ⟨fun _ => d / n, ?_, ?_⟩
    · simp; field_simp
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linarith

/-- Empty coalitions contribute the tautology 0 ≤ 0. -/
def PoolCore (k : ℝ) (A B : Fin r → ℝ) : Prop :=
  (∑ i, A i) + (∑ i, B i) ≤ 0 ∧
  ∀ S T : Finset (Fin r), 0 ≤
    ((S.card : ℝ) + T.card) * ((∑ i ∈ S, A i) + ∑ j ∈ T, B j) +
      k * ((S.card : ℝ) - T.card)^2

theorem pairZero {A B : Fin r → ℝ} (h : PoolCore k A B) (i j : Fin r) :
    A i + B j = 0 := by
  have pos : ∀ a b, 0 ≤ A a + B b := by
    intro a b
    have g := h.2 {a} {b}
    simp at g
    linarith
  have row : ∀ a ∈ univ, 0 ≤ ∑ b, (A a + B b) :=
    fun a _ => sum_nonneg fun b _ => pos a b
  have z : (∑ a, ∑ b, (A a + B b)) = 0 := by
    apply le_antisymm _ (sum_nonneg row)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, ← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h.1
  exact (sum_eq_zero_iff_of_nonneg (fun b _ => pos i b)).mp
    ((sum_eq_zero_iff_of_nonneg row).mp z i (mem_univ i)) j (mem_univ j)

theorem imbalance {m l : ℕ} (hm : m ≤ r) (h : l < m)
    (hk : 0 ≤ k) (ht : -(k) ≤ (2 * (r : ℝ) - 1) * t) :
    0 ≤ ((m : ℝ) + l) * (m * t + l * (-t)) + k * ((m : ℝ) - l)^2 := by
  have one : (l : ℝ) + 1 ≤ m := by exact_mod_cast h
  have size : (m : ℝ) + l ≤ 2 * (r : ℝ) - 1 := by
    have : m + l + 1 ≤ 2 * r := by omega
    have w : (m : ℝ) + l + 1 ≤ 2 * (r : ℝ) := by exact_mod_cast this
    linarith
  have g : -k ≤ ((m : ℝ) + l) * t := by
    rcases le_total 0 t with hp|hp
    · exact (neg_nonpos.mpr hk).trans (mul_nonneg (by positivity) hp)
    exact ht.trans (mul_le_mul_of_nonpos_right size hp)
  have g' : 0 ≤ ((m : ℝ) + l) * t + k * ((m : ℝ) - l) := by
    linarith [mul_le_mul_of_nonneg_left one hk]
  linarith [mul_nonneg (show 0 ≤ (m : ℝ) - l by linarith) g']

theorem radius (hr : 0 < r) (hk : 0 ≤ k) :
    PoolCore (r := r) k (fun _ => t) (fun _ => -t) ↔ |t| ≤ k / (2 * (r : ℝ) - 1) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have den : 0 < 2 * (r : ℝ) - 1 := by linarith
  rw [le_div_iff₀ den, ← abs_of_pos den, ← abs_mul, abs_le]
  constructor
  · intro core
    let i : Fin r := ⟨0, hr⟩
    have h₁ := core.2 univ (univ.erase i)
    have h₂ := core.2 (univ.erase i) univ
    simp only [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, Nat.cast_sub hr, Nat.cast_one] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    refine ⟨by simp, ?_⟩
    intro S T
    have hs : S.card ≤ r := by simpa using card_le_univ S
    have ht : T.card ≤ r := by simpa using card_le_univ T
    simp only [sum_const, nsmul_eq_mul]
    rcases lt_trichotomy T.card S.card with h|h|h
    · exact imbalance hs h hk (by linarith)
    · rw [h]
      simp
    · have g := imbalance (t := -t) ht h hk (by linarith)
      linarith

theorem coreIff (hr : 0 < r) (hk : 0 ≤ k) (A B : Fin r → ℝ) :
    PoolCore k A B ↔ ∃ t : ℝ, A = (fun _ => t) ∧ B = (fun _ => -t) ∧
      |t| ≤ k / (2 * (r : ℝ) - 1) := by
  constructor
  · intro h
    let i : Fin r := ⟨0,hr⟩
    have ha : A = fun _ => A i := by
      funext j
      linarith [pairZero h i i, pairZero h j i]
    have hb : B = fun _ => -A i := by
      funext j
      linarith [pairZero h i j]
    exact ⟨A i, ha, hb, (radius hr hk).mp (ha ▸ hb ▸ h)⟩
  rintro ⟨t, rfl, rfl, ht⟩
  exact (radius hr hk).mpr ht

/-- Competitive demand for the signed service and the resulting two payoffs. -/
def Competitive (k t : ℝ) : Prop :=
  ∃ p a b : ℝ, a + b = 0 ∧ t = p * (1 - a) - k * a^2 ∧
    -t = p * (-1 - b) - k * b^2 ∧
    (∀ q : ℝ, p * (1 - q) - k * q^2 ≤ t) ∧
    ∀ q : ℝ, p * (-1 - q) - k * q^2 ≤ -t

theorem competitiveIff (hk : 0 < k) : Competitive k t ↔ t = 0 := by
  constructor
  · rintro ⟨p,a,b,_,_,_,ha,hb⟩
    have eq : t = p := by linarith [ha 0, hb 0]
    have g := ha (-p / (2*k))
    rw [eq] at g
    field_simp at g
    have : p^2 ≤ 0 := by linarith
    nlinarith
  rintro rfl
  exact ⟨0,0,0,by ring,by ring,by ring,
    fun q => by nlinarith [mul_nonneg hk.le (sq_nonneg q)],
    fun q => by nlinarith [mul_nonneg hk.le (sq_nonneg q)]⟩

theorem edgeworth (hk : 0 < k) :
    (∀ r : ℕ, 0 < r → PoolCore (r := r) k (fun _ => t) (fun _ => -t)) ↔
      Competitive k t := by
  rw [competitiveIff hk]
  constructor
  · intro h
    by_contra ht
    have hp := abs_pos.mpr ht
    obtain ⟨n,hn⟩ := exists_nat_gt (k / |t|)
    have g := (radius (Nat.succ_pos n) hk.le).mp (h _ (Nat.succ_pos n))
    push_cast at g
    rw [le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) < 2 * ((n : ℝ) + 1) - 1)] at g
    nlinarith [(div_lt_iff₀ hp).mp hn, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]
  rintro rfl r hr
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact (radius hr hk.le).mpr (by rw [abs_zero]; exact div_nonneg hk.le (by linarith))
end Welfare
