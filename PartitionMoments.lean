import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first terms of the partial theta formula, the interior saddle, and the endpoint law. -/

open Filter
open scoped BigOperators Topology

namespace PartitionMoments

/-- The shift in the partial theta series for Garvan's rank. -/
def rankShift (j s : ℕ) : ℕ := (j - 1) * s^2 + s.choose 2

@[simp] theorem rankShift_one (j : ℕ) : rankShift j 1 = j - 1 := by
  simp [rankShift]

/-- The onset of the term with theta index `s` in moment order `2*k`. -/
def momentShift (j k s : ℕ) : ℕ := k * s + rankShift j s

@[simp] theorem momentShift_one (j k : ℕ) : momentShift j k 1 = k + (j - 1) := by
  simp [momentShift]

@[simp] theorem momentShift_two (j k : ℕ) : momentShift j k 2 = 2 * k + 4 * (j - 1) + 1 := by
  norm_num [momentShift, rankShift]
  omega

private theorem momentShift_second_le {j k s : ℕ} (hs : 2 ≤ s) :
    momentShift j k 2 ≤ momentShift j k s := by
  unfold momentShift rankShift
  exact Nat.add_le_add (Nat.mul_le_mul_left k hs)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)) (Nat.choose_le_choose 2 hs))

/-- The finite partial theta convolution, with `A s d` the coefficient
remaining after removal of the initial power of the theta term. -/
def thetaMoment (A : ℕ → ℕ → ℤ) (j k n : ℕ) : ℤ :=
  ∑ s ∈ Finset.Icc 1 n, if momentShift j k s ≤ n then
    (-1 : ℤ)^(s-1) * A s (n - momentShift j k s) else 0

private theorem thetaMoment_before_second (A : ℕ → ℕ → ℤ) {j k n : ℕ} (hn : 1 ≤ n)
    (h : n < momentShift j k 2) :
    thetaMoment A j k n =
      if k + (j - 1) ≤ n then A 1 (n - (k + (j - 1))) else 0 := by
  unfold thetaMoment
  rw [Finset.sum_eq_single 1]
  · simp
  · intro s hs hne
    have hs₂ : 2 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
    exact if_neg (not_le_of_gt (h.trans_le (momentShift_second_le hs₂)))
  · simp [Finset.mem_Icc, hn]

theorem thetaMoment_shifted_eq (A : ℕ → ℕ → ℤ) {j k n : ℕ}
    (hj : 2 ≤ j) (hn : j + 1 ≤ n) (h : n < 2 * k + j) :
    thetaMoment A j k n = thetaMoment A 1 k (n - (j - 1)) := by
  have h₁ : n < momentShift j k 2 := by rw [momentShift_two]; omega
  have h₂ : n - (j - 1) < momentShift 1 k 2 := by rw [momentShift_two]; omega
  rw [thetaMoment_before_second _ (by omega) h₁, thetaMoment_before_second _ (by omega) h₂]
  simp only [Nat.sub_self, add_zero]
  rw [show n - (j - 1) - k = n - (k + (j - 1)) by omega]
  by_cases h₃ : k + (j - 1) ≤ n
  · rw [if_pos h₃, if_pos (by omega)]
  · rw [if_neg h₃, if_neg (by omega)]

private theorem thetaMoment_crank_first_two (A : ℕ → ℕ → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    thetaMoment A 1 k (2 * k + 1) = A 1 (k + 1) - A 2 0 := by
  unfold thetaMoment
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (2 * k + 1) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hs ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [momentShift_one, Nat.sub_self, add_zero, show k ≤ 2 * k + 1 by omega,
      if_true, Nat.reduceSub, pow_zero, one_mul, momentShift_two, le_refl, pow_one, neg_mul]
    rw [show 2*k+1-k = k+1 by omega]
    ring
  · intro s hs hne
    have hs₃ : 3 ≤ s := by
      have hlow := (Finset.mem_Icc.mp hs).1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      omega
    have hprod := Nat.mul_le_mul_left k hs₃
    have hchoose := Nat.choose_le_choose 2 hs₃
    change 3 ≤ s.choose 2 at hchoose
    apply if_neg
    simp only [momentShift, rankShift, Nat.sub_self, zero_mul, zero_add]
    omega

/-- The (j)-rank minus shifted crank first difference is the constant
coefficient of the second theta term. -/
theorem thetaMoment_first_difference (A : ℕ → ℕ → ℤ) {j k : ℕ} (hj : 2 ≤ j) (hk : 1 ≤ k) :
    thetaMoment A j k (2 * k + j) - thetaMoment A 1 k (2 * k + 1) = A 2 0 := by
  rw [thetaMoment_before_second A (by omega) (by rw [momentShift_two]; omega),
    thetaMoment_crank_first_two A hk, if_pos (by omega)]
  rw [show 2*k+j-(k+(j-1)) = k+1 by omega]
  ring

open PowerSeries in
/-- The symmetrized moment series after the partial theta convolution. -/
noncomputable def symMoment (P : PowerSeries ℤ) (j k n : ℕ) : ℤ :=
  thetaMoment (fun s d => coeff ℤ d (P * (1 + X^s) *
    (invOfUnit (1 - X^s) 1)^(2*k))) j k n

theorem symMoment_shifted_eq (P : PowerSeries ℤ) {j k n : ℕ}
    (hj : 2 ≤ j) (hn : j + 1 ≤ n) (h : n < 2 * k + j) :
    symMoment P j k n = symMoment P 1 k (n - (j - 1)) :=
  thetaMoment_shifted_eq _ hj hn h

theorem symMoment_first_difference (P : PowerSeries ℤ)
    (hP : PowerSeries.constantCoeff ℤ P = 1) {j k : ℕ} (hj : 2 ≤ j) (hk : 1 ≤ k) :
    symMoment P j k (2*k+j) - symMoment P 1 k (2*k+1) = 1 := by
  unfold symMoment
  rw [thetaMoment_first_difference _ hj hk]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hP]

/-- The partial theta sum gives exactly the first partition difference
when the deficit is smaller than the rank itself. -/
theorem endpoint_first_term (p : ℕ → ℤ) {j m d : ℕ} (hd : d < m) :
    thetaMoment (fun s t => p t - if s ≤ t then p (t-s) else 0) j m (m + (j - 1) + d) =
      p d - (if 1 ≤ d then p (d-1) else 0) := by
  rw [thetaMoment_before_second _ (by omega) (by rw [momentShift_two]; omega),
    if_pos (by omega), Nat.add_sub_cancel_left]

/-- The phase governing the `√n` moment regime. -/
noncomputable def phase (B c x : ℝ) : ℝ := c * Real.log x + B * Real.sqrt (1-x)

/-- Magnitude of the second derivative of the phase. -/
noncomputable def curvature (B c x : ℝ) : ℝ :=
  c / x^2 + B / (4 * (1-x) * Real.sqrt (1-x))

theorem hasDerivAt_phase (B c x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (phase B c) (c / x - B / (2 * Real.sqrt (1-x))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
  have hd := (Real.hasDerivAt_sqrt hx1).comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
  convert ((Real.hasDerivAt_log hx0).const_mul c).add (hd.const_mul B) using 1
  simp [phase, div_eq_mul_inv]
  ring

theorem hasDerivAt_deriv_phase (B c x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (phase B c)) (-curvature B c x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hr : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.2 hx1).ne'
  have hroot := (Real.hasDerivAt_sqrt hx1.ne').comp x
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
  have hquot₁ := (hasDerivAt_const x c).div (hasDerivAt_id x) hx0
  have hquot₂ := (hasDerivAt_const x B).div (hroot.const_mul 2) (mul_ne_zero (by norm_num) hr)
  have hslope : HasDerivAt (fun y : ℝ => c / y - B / (2 * Real.sqrt (1 - y)))
      (-curvature B c x) x := by
    convert hquot₁.sub hquot₂ using 1
    have hden : 4 * (1 - x) * Real.sqrt (1 - x) =
        (2 * Real.sqrt (1 - x))^2 * Real.sqrt (1 - x) := by
      rw [mul_pow, Real.sq_sqrt hx1.le]
      ring
    simp [curvature, hden]
    field_simp [hx0, hr]
    ring
  apply hslope.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (hasDerivAt_phase B c y hy).deriv

theorem curvature_pos {B c x : ℝ} (hB : 0 < B) (hc : 0 < c) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < curvature B c x := by
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  unfold curvature
  positivity

theorem phase_strictConcave {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    StrictConcaveOn ℝ (Set.Ioo (0:ℝ) 1) (phase B c) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo ..)
  · intro x hx
    exact (hasDerivAt_phase B c x hx).continuousAt.continuousWithinAt
  · intro x hx
    have h := (hasDerivAt_deriv_phase B c x hx).deriv
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, h] using
      neg_neg_of_pos (curvature_pos hB hc hx)

/-- Dominated passage from endpoint weights to each normalized limiting moment.
The input `f n d` is the weight at deficit `d`, divided by the endpoint weight. -/
theorem tendsto_endpoint_moment (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (k : ℕ)
    (hf : ∀ d, Tendsto (fun n => f n d) atTop (𝓝 (g d)))
    (hbound : ∃ A : ℕ → ℝ, Summable A ∧ ∀ (n d : ℕ), ‖(1 + (d : ℝ)^k) * f n d‖ ≤ A d)
    (hg : (∑' d, g d) ≠ 0) :
    Tendsto (fun n => (∑' d : ℕ, (d : ℝ)^k * f n d) / (∑' d, f n d)) atTop
      (𝓝 ((∑' d : ℕ, (d : ℝ)^k * g d) / (∑' d, g d))) := by
  obtain ⟨A, hA, hb⟩ := hbound
  have hpow (d : ℕ) : 0 ≤ (d : ℝ)^k := by positivity
  have hd (n d : ℕ) : ‖f n d‖ ≤ A d := by
    have hh := hb n d
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + (d : ℝ)^k)] at hh
    nlinarith [norm_nonneg (f n d), mul_nonneg (hpow d) (norm_nonneg (f n d))]
  have hm (n d : ℕ) : ‖(d : ℝ)^k * f n d‖ ≤ A d := by
    have hh := hb n d
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + (d : ℝ)^k)] at hh
    rw [norm_mul, Real.norm_of_nonneg (hpow d)]
    nlinarith [norm_nonneg (f n d)]
  have hden := tendsto_tsum_of_dominated_convergence hA hf (Filter.Eventually.of_forall hd)
  have hnum := tendsto_tsum_of_dominated_convergence hA
    (fun d => tendsto_const_nhds.mul (hf d)) (Filter.Eventually.of_forall hm)
  exact hnum.div hden hg

end PartitionMoments
