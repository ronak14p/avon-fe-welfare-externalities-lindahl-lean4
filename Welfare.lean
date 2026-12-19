import Spillovers
import Replicas

open Finset
noncomputable section
namespace Welfare
variable {I : Type} [Fintype I]

/-- The linear budget version of demand for any utility representation. -/
theorem demandBridge {E : Type} (rel : E → E → Prop) (u c : E → ℝ) (x : E) (w : ℝ)
    (rep : ∀ a b, rel a b ↔ u b ≤ u a) :
    (c x ≤ w ∧ ∀ y, c y ≤ w → rel x y) ↔ Best u c w x := by
  simp only [Best, rep]

theorem relationFirst {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {d : X → E} (hd : Continuous d)
    {u : I → X → ℝ} {w : I → ℝ} {x : I → X} {p : StrongDual ℝ E}
    {Y : Set E} {z e : E} (hz : z ∈ Y) (market : ∑ i, d (x i) = e + z)
    (income : ∑ i, w i = p (e + z)) (profitMax : ∀ t ∈ Y, p t ≤ p z)
    (rel : I → X → X → Prop) (rep : ∀ i a b, rel i a b ↔ u i b ≤ u i a)
    (opt : ∀ i, p (d (x i)) ≤ w i ∧ ∀ y, p (d y) ≤ w i → rel i (x i) y)
    (lns : ∀ i, LNS (u i)) (y : I → X) (feasible : (∑ i, d (y i)) - e ∈ Y)
    (weak : ∀ i, rel i (y i) (x i)) : ∀ i, rel i (x i) (y i) := by
  have best := fun i => (demandBridge (rel i) (u i) (p ∘ d) (x i) (w i) (rep i)).mp (opt i)
  intro i
  rw [rep]
  by_contra! h
  exact (first hd hz market income profitMax best lns).2 y feasible
    ⟨fun j _ => (rep j _ _).mp (weak j), i, mem_univ i, h⟩

def service (b a : I → ℝ) (i : I) (y : ℝ × Level) :=
  y.1 + b i * y.2.val - a i * y.2.val ^ 2

omit [Fintype I] in
theorem serviceLNS (a b : I → ℝ) (i : I) : LNS (service b a i) := by
  intro x
  rw [mem_closure_iff]
  intro o ho hx
  obtain ⟨m,hm,hg⟩ := mem_closure_iff.mp (cashLNS 0 x.1) _
    (ho.preimage (continuous_id.prodMk (continuous_const (y := x.2)))) hx
  refine ⟨(m,x.2), hm, ?_⟩
  change x.1 + 0 < m + 0 at hg
  change service b a i x < service b a i (m,x.2)
  simp only [service]
  linarith

theorem servicePrices (a b w : I → ℝ) (z : Level) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, 0 ≤ b i - 2 * a i * z.val) :
    let r := fun i => b i - 2 * a i * z.val
    Lindahl (service b a) id (fun i y => r i * y.val)
      (fun y => (∑ i, r i) * y.val) w (fun i => w i - r i * z.val) z := by
  intro r
  constructor
  · simp [Affordable, sum_sub_distrib, sum_mul]
  · exact fun i y => mul_nonneg (h i) y.property
  · intro y
    rw [sum_mul]
  · intro i
    refine ⟨by simp, ?_⟩
    intro y hy
    simp only [service,id_eq,r] at hy ⊢
    linarith [mul_nonneg (ha i) (sq_nonneg (y.2.val - z.val))]

/-- Constant transfers can be chosen to recover every efficient distribution. -/
theorem implement {k b q : ℝ} {d R : I → ℝ} (eff : Efficient k b d q R) :
    ∃ L : I → ℝ, (∀ i, d i * q + L i = R i) ∧
      ∀ y, profit k b y - ∑ i, (d i * y + L i) ≤ profit k b q - ∑ i, (d i * q + L i) := by
  refine ⟨fun i => R i - d i * q, fun i => by ring, ?_⟩
  intro y
  rw [sum_add_distrib, sum_add_distrib]
  linarith [pigou.mp eff y]

theorem dealIff {k : ℝ} (hk : 0 < k) (b τ F : ℝ) (d R : I → ℝ) :
    (∃ S, seller k b (choice k b τ) R + F ≤ seller k b (choice k b (∑ i, d i)) S ∧
      ∀ i, resident d R (choice k b τ) i ≤ resident d S (choice k b (∑ j, d j)) i) ↔
    F ≤ (τ - ∑ i, d i)^2 / (4*k) := by
  rw [bargain, loss hk]

/-- Exact range of the mispricing loss when the signed error is a pool premium. -/
theorem lossBand {r : ℕ} {k t : ℝ} (hr : 0 < r) (hk : 0 < k) (b : ℝ) (d : I → ℝ) :
    PoolCore (r := r) k (fun _ => t) (fun _ => -t) ↔
    social k b d (choice k b (∑ i, d i)) - social k b d (choice k b ((∑ i, d i) + t)) ≤
      k / (4 * (2 * (r : ℝ) - 1)^2) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < 2 * (r : ℝ) - 1 := by linarith
  rw [radius hr hk.le, loss hk, add_sub_cancel_left]
  have h := div_pos hk hp
  rw [← sq_le_sq₀ (abs_nonneg t) h.le, sq_abs, div_pow]
  field_simp

theorem funding {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {u : I → X × Z → ℝ} {a : X → ℝ} {r : I → Z → ℝ} {C : Z → ℝ}
    {w : I → ℝ} {x : I → X} {z : Z}
    (h : Lindahl u a r C w x z) (ha : Continuous a)
    (hr : ∀ i, Continuous (r i)) (lns : ∀ i, LNS (u i)) : ∑ i, r i z = C z := by
  have lower : ∑ i, w i ≤ ∑ i, (a (x i) + r i z) :=
    sum_le_sum fun i _ => weakBill (h.demand i) (lns i)
      ((ha.comp continuous_fst).add ((hr i).comp continuous_snd)) (y := (x i,z)) le_rfl
  rw [sum_add_distrib] at lower
  exact le_antisymm (h.supply z) (le_of_add_le_add_left (h.feasible.trans lower))

/-- Equal distribution of the surplus turns a strict total gain into a unanimous gain. -/
theorem unanimous {n : ℕ} (hn : 0 < n) (k d : ℝ) (v : Fin n → ℝ) :
    Beats n k d (∑ i, v i) ↔
    ∃ q pay : Fin n → ℝ, ∑ i, q i = d ∧ ∑ i, pay i ≤ -k * ∑ i, (q i)^2 ∧
      ∀ i, v i < pay i := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨q,hq,hv⟩
    let δ := (-k * ∑ i, (q i)^2 - ∑ i, v i) / n
    have pd : 0 < δ := div_pos (sub_pos.mpr hv) hp
    refine ⟨q,fun i => v i + δ,hq,?_,fun _ => lt_add_of_pos_right _ pd⟩
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold δ
    field_simp
    linarith
  rintro ⟨q,pay,hq,hp',g⟩
  exact ⟨q,hq,lt_of_lt_of_le (sum_lt_sum_of_nonempty
    ⟨⟨0,hn⟩,mem_univ _⟩ fun i _ => g i) hp'⟩

theorem shrinks {r s : ℕ} {k t : ℝ} (hr : 0 < r) (hrs : r < s) (hk : 0 < k) :
    (PoolCore (r := s) k (fun _ => t) (fun _ => -t) →
      PoolCore (r := r) k (fun _ => t) (fun _ => -t)) ∧
    ∃ a : ℝ, PoolCore (r := r) k (fun _ => a) (fun _ => -a) ∧
      ¬ PoolCore (r := s) k (fun _ => a) (fun _ => -a) := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (r : ℝ) < s := by exact_mod_cast hrs
  have pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  have lt := div_lt_div_of_pos_left hk pos (by linarith : 2 * (r : ℝ) - 1 < 2 * (s : ℝ) - 1)
  simp only [radius hr hk.le, radius (hr.trans hrs) hk.le]
  exact ⟨fun h => h.trans lt.le, k / (2 * (r : ℝ) - 1), by rw [abs_of_pos (div_pos hk pos)],
    by rw [abs_of_pos (div_pos hk pos)]; exact lt.not_ge⟩

theorem physicalCore {E X Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [TopologicalSpace Z] (p : StrongDual ℝ E) (e : I → E)
    (input : Z → E) (bundle : X → E) (hd : Continuous bundle)
    {u : I → X × Z → ℝ} {r : I → Z → ℝ} {x : I → X} {z : Z}
    (clears : (∑ i, bundle (x i)) + input z = ∑ i, e i)
    (positive : ∀ i b, 0 ≤ r i b) (supply : ∀ b, ∑ i, r i b ≤ p (input b))
    (demand : ∀ i, Best (u i) (fun t => p (bundle t.1) + r i t.2) (p (e i)) (x i,z))
    (hr : ∀ i, Continuous (r i)) (lns : ∀ i, LNS (u i))
    (s : Finset I) (y : I → X) (b : Z)
    (resources : (∑ i ∈ s, bundle (y i)) + input b = ∑ i ∈ s, e i) :
    ¬ Gain s (fun i => u i (x i,z)) (fun i => u i (y i,b)) := by
  have h : Lindahl u (p ∘ bundle) r (p ∘ input) (p ∘ e) x z := by
    refine ⟨?_,positive,supply,demand⟩
    simp only [Affordable, Function.comp_apply, ← map_sum, ← map_add, clears, le_refl]
  apply strongCore h (p.continuous.comp hd) hr lns s y b
  simp only [Affordable, Function.comp_apply, ← map_sum, ← map_add, resources, le_refl]
end Welfare
