import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

noncomputable section
namespace Welfare
open Finset
variable {I X : Type}

/-- A feasible choice maximizing utility on the closed budget. -/
def Best (u c : X → ℝ) (w : ℝ) (x : X) : Prop :=
  c x ≤ w ∧ ∀ y, c y ≤ w → u y ≤ u x

def LNS [TopologicalSpace X] (u : X → ℝ) : Prop :=
  ∀ x, x ∈ closure {y | u x < u y}

theorem weakBill [TopologicalSpace X] {u c : X → ℝ} {w : ℝ} {x y : X}
    (best : Best u c w x) (localU : LNS u) (pc : Continuous c) (hy : u x ≤ u y) :
    w ≤ c y := by
  by_contra! h
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp (localU y) _ (isOpen_lt pc (continuous_const (y := w))) h
  exact (hy.trans_lt hz').not_ge (best.2 z (le_of_lt hz))

def Gain (s : Finset I) (u v : I → ℝ) : Prop :=
  (∀ i ∈ s, u i ≤ v i) ∧ ∃ i ∈ s, u i < v i

theorem excess [TopologicalSpace X] (s : Finset I) {u c : I → X → ℝ} {w : I → ℝ}
    {x y : I → X} (opt : ∀ i, Best (u i) (c i) (w i) (x i))
    (lns : ∀ i, LNS (u i)) (pc : ∀ i, Continuous (c i))
    (g : Gain s (fun i => u i (x i)) (fun i => u i (y i))) :
    ∑ i ∈ s, w i < ∑ i ∈ s, c i (y i) := by
  obtain ⟨i, hi, h⟩ := g.2
  exact sum_lt_sum (fun j hj => weakBill (opt j) (lns j) (pc j) (g.1 j hj))
    ⟨i, hi, lt_of_not_ge fun hb => h.not_ge ((opt i).2 _ hb)⟩

variable [Fintype I] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Aggregate production set, with profits already included in total income. -/
theorem first {d : X → E} [TopologicalSpace X] (hd : Continuous d)
    {u : I → X → ℝ} {w : I → ℝ} {x : I → X} {p : StrongDual ℝ E}
    {Y : Set E} {z e : E} (hz : z ∈ Y) (market : ∑ i, d (x i) = e + z)
    (income : ∑ i, w i = p (e + z)) (profit : ∀ t ∈ Y, p t ≤ p z)
    (opt : ∀ i, Best (u i) (p ∘ d) (w i) (x i)) (lns : ∀ i, LNS (u i)) :
    (∑ i, d (x i) - e ∈ Y) ∧ ∀ y : I → X, (∑ i, d (y i)) - e ∈ Y →
      ¬ Gain univ (fun i => u i (x i)) (fun i => u i (y i)) := by
  refine ⟨by simpa [market] using hz, ?_⟩
  intro y hy gain
  have h := excess (c := fun _ => p ∘ d) (y := y) univ opt lns
    (fun _ => p.continuous.comp hd) gain
  simp only [Function.comp_apply, income, ← map_sum, map_add] at h
  have h' := profit _ hy
  rw [map_sub] at h'
  linarith

section Public
variable {Z : Type}
variable {u : I → X × Z → ℝ} {a : X → ℝ} {r : I → Z → ℝ} {C : Z → ℝ}
    {w : I → ℝ} {x : I → X} {z : Z}

def Affordable (a : X → ℝ) (C : Z → ℝ) (w : I → ℝ) (s : Finset I)
    (y : I → X) (b : Z) : Prop := (∑ i ∈ s, a (y i)) + C b ≤ ∑ i ∈ s, w i

structure Lindahl (u : I → X × Z → ℝ) (a : X → ℝ) (r : I → Z → ℝ)
    (C : Z → ℝ) (w : I → ℝ) (x : I → X) (z : Z) : Prop where
  feasible : Affordable a C w univ x z
  nonneg : ∀ i b, 0 ≤ r i b
  supply : ∀ b, ∑ i, r i b ≤ C b
  demand : ∀ i, Best (u i) (fun t => a t.1 + r i t.2) (w i) (x i, z)

theorem cover (h : Lindahl u a r C w x z) {s : Finset I} {y : I → X} {b : Z}
    (f : Affordable a C w s y b) : (∑ i ∈ s, (a (y i) + r i b)) ≤ ∑ i ∈ s, w i := by
  rw [sum_add_distrib]
  exact (add_le_add_right ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => h.nonneg i b)).trans (h.supply b)) _).trans f

theorem core (h : Lindahl u a r C w x z) (s : Finset I) (ne : s.Nonempty)
    (y : I → X) (b : Z) (f : Affordable a C w s y b) :
    ¬ ∀ i ∈ s, u i (x i,z) < u i (y i,b) := by
  intro g
  apply (cover h f).not_gt
  exact sum_lt_sum_of_nonempty ne fun i hi =>
    lt_of_not_ge fun hb => (g i hi).not_ge ((h.demand i).2 (y i,b) hb)

variable [TopologicalSpace X] [TopologicalSpace Z]
theorem strongCore (h : Lindahl u a r C w x z) (ha : Continuous a)
    (hr : ∀ i, Continuous (r i)) (lns : ∀ i, LNS (u i)) (s : Finset I)
    (y : I → X) (b : Z) (f : Affordable a C w s y b) :
    ¬ Gain s (fun i => u i (x i,z)) (fun i => u i (y i,b)) := by
  intro g
  exact (cover h f).not_gt (excess (y := fun i => (y i,b)) s h.demand lns
    (fun i => (ha.comp continuous_fst).add ((hr i).comp continuous_snd)) g)

theorem publicEfficient (h : Lindahl u a r C w x z) (ha : Continuous a)
    (hr : ∀ i, Continuous (r i)) (lns : ∀ i, LNS (u i)) :
    Affordable a C w univ x z ∧ ∀ y b, Affordable a C w univ y b →
      ¬ Gain univ (fun i => u i (x i,z)) (fun i => u i (y i,b)) :=
  ⟨h.feasible, strongCore h ha hr lns univ⟩
end Public

/-- Upper contour assumptions only at the target. -/
structure Contours (u : I → E → ℝ) (D : I → Set E) (x : I → E) : Prop where
  valid : ∀ i, x i ∈ D i
  weak : ∀ i, Convex ℝ {y | y ∈ D i ∧ u i (x i) ≤ u i y}
  strictOpen : ∀ i, IsOpen {y | y ∈ D i ∧ u i (x i) < u i y}
  mix : ∀ i y z, y ∈ D i → z ∈ D i → u i (x i) < u i y → u i (x i) ≤ u i z →
    ∀ a b : ℝ, 0 < a → 0 ≤ b → a + b = 1 → u i (x i) < u i (a • y + b • z)

def BetterTotals (u : I → E → ℝ) (D : I → Set E) (x : I → E) : Set E :=
  {v | ∃ y : I → E, (∀ i, y i ∈ D i ∧ u i (x i) ≤ u i (y i)) ∧
    (∃ i, u i (x i) < u i (y i)) ∧ ∑ i, y i = v}

variable {U : I → E → ℝ} {D : I → Set E} {x : I → E}

theorem totalsConvex (h : Contours U D x) : Convex ℝ (BetterTotals U D x) := by
  rintro _ ⟨y, hy, ⟨i, hi⟩, rfl⟩ _ ⟨z, hz, ⟨j, hj⟩, rfl⟩ a b ha hb hab
  refine ⟨fun k => a • y k + b • z k, fun k =>
    h.weak k (hy k) (hz k) ha hb hab, ?_, by rw [sum_add_distrib, smul_sum, smul_sum]⟩
  rcases ha.eq_or_lt with he|hp
  · have : b = 1 := by linarith
    exact ⟨j, by simpa [← he, this] using hj⟩
  exact ⟨i, h.mix i _ _ (hy i).1 (hz i).1 hi (hz i).2 _ _ hp hb hab⟩

theorem totalsOpen (h : Contours U D x) : IsOpen (BetterTotals U D x) := by
  classical
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨y, hy, ⟨i, hi⟩, rfl⟩
  let r := ∑ j ∈ univ \ {i}, y j
  have eq : y i + r = ∑ j, y j := by
    simp [r]
  refine ⟨(fun v => v - r) ⁻¹' {t | t ∈ D i ∧ U i (x i) < U i t}, ?_,
    (h.strictOpen i).preimage (continuous_id.sub continuous_const), ?_⟩
  · intro v hv
    change v - r ∈ D i ∧ U i (x i) < U i (v - r) at hv
    refine ⟨Function.update y i (v - r), ?_, ⟨i, by simpa using hv.2⟩, ?_⟩
    · intro j
      by_cases e : j = i
      · subst j
        simpa using And.intro hv.1 hv.2.le
      simpa [e] using hy j
    rw [sum_update_of_mem (mem_univ i)]
    exact sub_add_cancel v r
  · change (∑ j, y j) - r ∈ D i ∧ U i (x i) < U i ((∑ j, y j) - r)
    rw [← eq, add_sub_cancel_right]
    exact ⟨(hy i).1, hi⟩

/-- A price and balanced transfers supporting the prescribed efficient allocation. -/
theorem second (h : Contours U D x) (e : I → E)
    (clears : ∑ i, x i = ∑ i, e i) (efficient : (∑ i, e i) ∉ BetterTotals U D x)
    (live : ∃ i y, y ∈ D i ∧ U i (x i) < U i y) :
    ∃ (p : StrongDual ℝ E) (t : I → ℝ), p ≠ 0 ∧ ∑ i, t i = 0 ∧
      ∀ i, x i ∈ D i ∧ p (x i) = p (e i) + t i ∧
        ∀ y ∈ D i, p y ≤ p (e i) + t i → U i y ≤ U i (x i) := by
  classical
  obtain ⟨p, sep⟩ := geometric_hahn_banach_point_open (totalsConvex h) (totalsOpen h) efficient
  have high : ∀ i y, y ∈ D i → U i (x i) < U i y → p (x i) < p y := by
    intro i y hy gain
    have m : ∑ j, Function.update x i y j ∈ BetterTotals U D x := by
      refine ⟨_, ?_, ⟨i, by simpa using gain⟩, rfl⟩
      intro j
      by_cases hj : j = i
      · subst j
        simpa using And.intro hy gain.le
      simp [hj, h.valid j]
    have g := sep _ m
    rw [← clears, sum_update_of_mem (mem_univ i)] at g
    have eq := sum_update_of_mem (mem_univ i) x (x i)
    rw [Function.update_eq_self] at eq
    rw [eq, map_add, map_add] at g
    exact lt_of_add_lt_add_right g
  refine ⟨p, fun i => p (x i) - p (e i), ?_, ?_, ?_⟩
  · obtain ⟨i,y,hy,hg⟩ := live
    intro he
    simpa [he] using high i y hy hg
  · rw [sum_sub_distrib, ← map_sum, ← map_sum, clears, sub_self]
  intro i
  refine ⟨h.valid i, by ring, ?_⟩
  intro y hy cost
  exact le_of_not_gt fun bad => by linarith [high i y hy bad]
end Welfare
