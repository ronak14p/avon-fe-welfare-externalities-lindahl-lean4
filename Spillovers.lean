import Prices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace Welfare

theorem cashLNS (b : ℝ) : LNS (fun x : ℝ => x + b) := by
  intro x
  rw [mem_closure_iff]
  intro o ho hx
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨x + ε / 2, hb ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  change x + b < x + ε / 2 + b
  linarith

abbrev Level := Set.Ici (0 : ℝ)

theorem levelLNS (b : ℝ) : LNS (fun x : Level => x.val + b) := by
  intro x
  rw [mem_closure_iff]
  intro o ho hx
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp ho x hx
  let y : Level := ⟨x.val + ε / 2, show (0 : ℝ) ≤ x.val + ε / 2 from add_nonneg x.property (by positivity)⟩
  refine ⟨y, hb ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |x.val + ε/2 - x.val| < ε
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  change x.val + b < x.val + ε / 2 + b
  linarith

def OneGood (x : Level) (w b : ℝ) : Prop :=
  Best (fun a : Level => a.val + b) Subtype.val w x

/-- Price one. Holdings (1,0), endowments (1,0), other consumption held fixed. -/
theorem consumption (h : ℝ) :
    OneGood ⟨1,by simp [Level]⟩ 1 (h * 0) ∧ OneGood ⟨0,by simp [Level]⟩ 0 0 ∧
    ( (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ 1 ≤ a + h * b ∧
      (1 < a + h * b ∨ 0 < b)) ↔ 1 ≤ h) := by
  refine ⟨⟨le_rfl, fun _ hy => add_le_add_left hy _⟩, ⟨le_rfl, fun _ hy => add_le_add_left hy _⟩, ?_⟩
  constructor
  · rintro ⟨a,b,_,hb,he,hg,hs⟩
    have hp : 0 < b := by
      rcases hb.eq_or_lt with e|p
      · rw [← e] at hs he
        simp at hs
        linarith
      exact p
    exact le_of_mul_le_mul_right (by linarith : 1 * b ≤ h * b) hp
  intro hh
  exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simpa using hh,Or.inr one_pos⟩

def Supply (capacity q : ℝ) : Prop :=
  q ∈ Set.Icc 0 capacity ∧ ∀ y ∈ Set.Icc 0 capacity, (1 : ℝ)*y ≤ 1*q

/-- Two price-taking firms. The first output reduces the second firm's capacity. -/
theorem production (h : ℝ) :
    Supply 1 1 ∧ Supply (h * (1 - 1)) 0 ∧ OneGood ⟨1,by simp [Level]⟩ (1 + 0) 0 ∧
    ((∃ q z : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ z ∧ z ≤ h * (1 - q) ∧ 1 < q + z) ↔ 1 < h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, fun _ hy => by simpa using hy.2⟩
  · simp [Supply]
  · simp [OneGood, Best]
  constructor
  · rintro ⟨q,z,_,hq,_,hz,hg⟩
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right bad (sub_nonneg.mpr hq)]
  intro hh
  exact ⟨0,h,le_rfl,zero_le_one,by linarith,by simp,by simpa using hh⟩

variable {I : Type} [Fintype I]
def profit (k b q : ℝ) := -k * (q - b)^2
def social (k b : ℝ) (d : I → ℝ) (q : ℝ) := profit k b q - (∑ i, d i) * q
def choice (k b τ : ℝ) := b - τ / (2*k)
def seller (k b q : ℝ) (R : I → ℝ) := profit k b q - ∑ i, R i
def resident (d R : I → ℝ) (q : ℝ) (i : I) := R i - d i * q
def Efficient (k b : ℝ) (d : I → ℝ) (q : ℝ) (R : I → ℝ) : Prop :=
  ∀ y S, seller k b q R ≤ seller k b y S →
    (∀ i, resident d R q i ≤ resident d S y i) →
    seller k b y S ≤ seller k b q R ∧ ∀ i, resident d S y i ≤ resident d R q i

variable {k b τ q : ℝ} {d R : I → ℝ}

theorem accounting (k b q : ℝ) (d R : I → ℝ) :
    seller k b q R + ∑ i, resident d R q i = social k b d q := by
  simp only [seller,resident,social,sum_sub_distrib, ← sum_mul]
  ring

theorem paretoIff : Efficient k b d q R ↔ ∀ y, social k b d y ≤ social k b d q := by
  constructor
  · intro eff y
    let S : I → ℝ := fun i => R i + d i * (y-q)
    have h : ∀ i, resident d S y i = resident d R q i := by
      intro i
      unfold resident S
      ring
    have eq := accounting k b y d S
    simp_rw [h] at eq
    have eq' := accounting k b q d R
    by_contra! bad
    have m := eff y S (by linarith) (fun i => (h i).ge)
    linarith [m.1]
  intro maxU y S hs hr
  have total := maxU y
  rw [← accounting k b y d S, ← accounting k b q d R] at total
  constructor
  · linarith [sum_le_sum (s := univ) (fun i _ => hr i)]
  intro i
  by_contra! worse
  have g := sum_lt_sum (s := univ) (fun j _ => hr j) ⟨i,mem_univ i,worse⟩
  linarith

theorem squareGap (hk : 0 < k) (b τ y : ℝ) :
    profit k b (choice k b τ) - τ * choice k b τ - (profit k b y - τ*y) =
      k * (y - choice k b τ)^2 := by
  unfold profit choice
  field_simp
  ring

theorem taxedIff (hk : 0 < k) :
    (∀ y, profit k b y - τ*y ≤ profit k b q - τ*q) ↔ q = choice k b τ := by
  constructor
  · intro h
    by_contra bad
    linarith [h (choice k b τ), squareGap hk b τ q,
      mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))]
  rintro rfl y
  linarith [squareGap hk b τ y, mul_nonneg hk.le (sq_nonneg (y - choice k b τ))]

theorem pigou :
    Efficient k b d q R ↔ ∀ y,
      profit k b y - ∑ i, d i * y ≤ profit k b q - ∑ i, d i * q := by
  simp only [paretoIff, social, ← sum_mul]

theorem exactTax (hk : 0 < k) :
    Efficient k b d (choice k b τ) R ↔ τ = ∑ i, d i := by
  rw [paretoIff]
  unfold social
  rw [taxedIff hk]
  simp [choice, hk.ne']

theorem loss (hk : 0 < k) (b τ : ℝ) (d : I → ℝ) :
    social k b d (choice k b (∑ i, d i)) - social k b d (choice k b τ) =
      (τ - ∑ i, d i)^2 / (4*k) := by
  unfold social
  rw [squareGap hk]
  unfold choice
  field_simp
  ring

/-- A deal leaves each resident at least whole and covers a fixed cost on the seller side. -/
theorem bargain (k b q y F : ℝ) (d R : I → ℝ) :
    (∃ S, seller k b q R + F ≤ seller k b y S ∧
      ∀ i, resident d R q i ≤ resident d S y i) ↔
      F ≤ social k b d y - social k b d q := by
  constructor
  · rintro ⟨S,h,g⟩
    linarith [accounting k b q d R, accounting k b y d S,
      sum_le_sum (s := univ) (fun i _ => g i)]
  intro h
  let S : I → ℝ := fun i => R i + d i * (y-q)
  have g : ∀ i, resident d S y i = resident d R q i := by
    intro i
    unfold resident S
    ring
  have eq := accounting k b y d S
  simp_rw [g] at eq
  exact ⟨S, by linarith [accounting k b q d R], fun i => (g i).ge⟩
end Welfare
