import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
open Filter Set

namespace ProphetConservative

/-- The proposed simultaneous guarantee at quality `a`. -/
noncomputable def twoArrivalCurve (a : ℝ) : ℝ := min (1 / (2 - a)) (3 / 4)

/-- First-item acceptance probability when the prediction permits accepting it.
`A` and `B` are the expected shortfall and overflow relative to the first item. -/
noncomputable def firstAcceptance (A B : ℝ) : ℝ :=
  if B ≤ A then 1 else if A ≤ 1 / 3 then 0 else (B + (1 - A)) / (2 * B + (1 - A))

private theorem half_le_curve {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 / 2 ≤ twoArrivalCurve a := by
  apply le_min
  · apply (le_div_iff₀ (by linarith : 0 < 2 - a)).2
    linarith
  · norm_num

/-- The factor-revealing certificate for the same policy at every quality.
`C` is the overflow on paths where the advice can allow stopping at the first item. -/
theorem two_arrival_policy_bound {a A B C : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hA1 : A ≤ 1)
    (hB : 0 ≤ B) (hC : C ≤ B) (hcap : a * C ≤ (1 - a) * (1 - A)) :
    let p := firstAcceptance A B
    0 ≤ p ∧ p ≤ 1 ∧
      (1 + B) * twoArrivalCurve a ≤ 1 + B - ((1 - p) * A + p * C) ∧
      (1 + B) / 2 ≤ 1 + B - ((1 - p) * A + p * C) := by
  dsimp
  have hH : 0 ≤ 1 + B := by linarith
  have hd : 0 < 2 - a := by linarith
  have fromKnown (L : ℝ) (h : (2 - a) * L ≤ (1 - a) * (1 + B)) :
      (1 + B) * twoArrivalCurve a ≤ 1 + B - L := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hH).trans ?_
    rw [mul_one_div, div_le_iff₀ hd]
    nlinarith only [h]
  have fromQuarter (L : ℝ) (h : 4 * L ≤ 1 + B) :
      (1 + B) * twoArrivalCurve a ≤ 1 + B - L := by
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hH).trans (by linarith)
  have finish (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
      (h : (1 + B) * twoArrivalCurve a ≤ 1 + B - ((1 - p) * A + p * C)) :
      0 ≤ p ∧ p ≤ 1 ∧
        (1 + B) * twoArrivalCurve a ≤ 1 + B - ((1 - p) * A + p * C) ∧
        (1 + B) / 2 ≤ 1 + B - ((1 - p) * A + p * C) :=
    ⟨hp, hp1, h, (by simpa [div_eq_mul_inv] using
      (mul_le_mul_of_nonneg_left (half_le_curve ha ha1) hH).trans h)⟩
  by_cases hBA : B ≤ A
  · rw [firstAcceptance, if_pos hBA]
    refine finish 1 (by norm_num) le_rfl (fromKnown _ ?_)
    simp only [sub_self, zero_mul, one_mul, zero_add]
    by_cases hBsmall : B ≤ 1 - a
    · nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hC), hBsmall]
    · have hap : 0 < a := by linarith
      have hcap' : a * C ≤ (1 - a) * (1 - B) :=
        hcap.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      apply le_of_mul_le_mul_left ?_ hap
      nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hcap'),
        mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr (le_of_not_ge hBsmall))]
  · rw [firstAcceptance, if_neg hBA]
    by_cases hsmall : A ≤ 1 / 3
    · rw [if_pos hsmall]
      refine finish 0 le_rfl (by norm_num) (fromQuarter _ ?_)
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      linarith
    · rw [if_neg hsmall]
      let s := 1 - A
      have hs : 0 ≤ s := sub_nonneg.mpr hA1
      have hs' : s ≤ 2 / 3 := by dsimp [s]; linarith
      have hAs : A = 1 - s := by dsimp [s]; ring
      have hB' : 1 - s < B := by linarith
      have hD : 0 < 2 * B + s := by linarith
      have hnum : 0 ≤ B + s := by positivity
      change a * C ≤ (1 - a) * s at hcap
      have hreg :
          (1 - (B + s) / (2 * B + s)) * A + (B + s) / (2 * B + s) * C =
            (B * A + (B + s) * C) / (2 * B + s) := by
        have hsub : 1 - (B + s) / (2 * B + s) = B / (2 * B + s) := calc
          _ = (2 * B + s) / (2 * B + s) - (B + s) / (2 * B + s) := by
            rw [div_self hD.ne']
          _ = _ := by rw [← sub_div]; congr 1; ring
        rw [hsub, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      refine finish ((B + s) / (2 * B + s)) (div_nonneg hnum hD.le)
        ((div_le_one hD).2 (by linarith)) ?_
      by_cases hlarge : 2 / 3 ≤ a
      · apply fromQuarter
        rw [hreg, ← mul_div_assoc, div_le_iff₀ hD]
        have hCs : C ≤ s / 2 := by
          apply le_of_mul_le_mul_left ?_ (by linarith : 0 < a)
          nlinarith only [hcap, mul_nonneg hs (sub_nonneg.mpr hlarge)]
        have hpoly : 0 ≤ (1 + B) * (2 * B + s) - 4 * (B * A + (B + s) * (s / 2)) := by
          rw [hAs]
          calc
            _ = s * (2 - 3 * s) + (B - (1 - s)) * (2 - s) +
                  2 * (B - (1 - s)) ^ 2 := by ring
            _ ≥ 0 := add_nonneg
              (add_nonneg (mul_nonneg hs (by linarith))
                (mul_nonneg (sub_nonneg.mpr hB'.le) (by linarith)))
              (mul_nonneg (by norm_num) (sq_nonneg _))
        nlinarith only [hpoly, mul_nonneg hnum (sub_nonneg.mpr hCs)]
      · apply fromKnown
        rw [hreg, ← mul_div_assoc, div_le_iff₀ hD]
        by_cases hcut : a * B ≤ (1 - a) * s
        · have hcompare := mul_nonneg hd.le (mul_nonneg hnum (sub_nonneg.mpr hC))
          have hfactor := mul_nonneg hH (sub_nonneg.mpr hcut)
          rw [hAs] at *
          nlinarith only [hcompare, hfactor]
        · have hap : 0 < a := by
            by_contra! h
            have ha0 : a = 0 := le_antisymm h ha
            rw [ha0] at hcut
            simp at hcut
            linarith
          apply le_of_mul_le_mul_left ?_ hap
          have hfactor : 0 ≤ (a * B - (1 - a) * s) * (2 * (B + s) * (1 - a) - a * A) := by
            refine mul_nonneg (sub_nonneg.mpr (le_of_not_ge hcut)) ?_
            have hcoef : a ≤ 2 * (1 - a) := by linarith
            nlinarith only [mul_nonneg hnum (sub_nonneg.mpr hcoef),
              mul_nonneg ha (show 0 ≤ B + s - A by linarith)]
          have hcompare := mul_nonneg hd.le (mul_nonneg hnum (sub_nonneg.mpr hcap))
          rw [hAs] at *
          nlinarith only [hfactor, hcompare]

/-- Advice can depend on the second outcome, but the policy sees only the advice at the first
decision. The first item has been scaled to one. The second is accepted if reached. -/
noncomputable def twoArrivalReward {n : ℕ} (w y : Fin n → ℝ) (stop : ℝ → ℝ)
    (v : Fin n → ℝ) : ℝ :=
  ∑ i, w i * (stop (v i) + (1 - stop (v i)) * y i)

/-- Expected maximum in the normalized finite-law model. -/
noncomputable def twoArrivalMaximum {n : ℕ} (w y : Fin n → ℝ) : ℝ :=
  ∑ i, w i * max 1 (y i)

theorem two_arrival_simultaneous_policy {n : ℕ} (w y : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hy : ∀ i, 0 ≤ y i) :
    ∃ stop : ℝ → ℝ, (∀ v, 0 ≤ stop v ∧ stop v ≤ 1) ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ v : Fin n → ℝ,
        (∀ i, a * max 1 (y i) ≤ v i ∧ v i ≤ max 1 (y i)) →
        twoArrivalMaximum w y * twoArrivalCurve a ≤ twoArrivalReward w y stop v := by
  classical
  let A := ∑ i, w i * max (1 - y i) 0
  let B := ∑ i, w i * max (y i - 1) 0
  let p := firstAcceptance A B
  have hA1 : A ≤ 1 := calc
    _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (max_le (by linarith [hy i]) (by norm_num)) (hw i)
    _ = 1 := by simpa using hw1
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    obtain ⟨hp, hp1, _⟩ := two_arrival_policy_bound (a := 0) (C := 0)
      (by norm_num) (by norm_num) hA1 hB hB (by simpa using sub_nonneg.mpr hA1)
    exact ⟨hp, hp1⟩
  let stop (v : ℝ) := if v ≤ 1 then p else 0
  refine ⟨stop, fun v => ?_, fun a ha ha1 v hv => ?_⟩
  · dsimp [stop]
    split
    · exact hp
    · exact ⟨le_rfl, zero_le_one⟩
  let c (i : Fin n) := if a * max 1 (y i) ≤ 1 then max (y i - 1) 0 else 0
  let C := ∑ i, w i * c i
  have hCB : C ≤ B := Finset.sum_le_sum fun i _ => by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    dsimp [c]
    split
    · exact le_rfl
    · exact le_max_right _ _
  have hcap : a * C ≤ (1 - a) * (1 - A) := by
    have hsum : 1 - A = ∑ i, w i * (1 - max (1 - y i) 0) := by
      simp only [A, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
    rw [hsum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm a, mul_left_comm (1 - a)]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_cases h : y i ≤ 1
    · simp only [c, max_eq_right (sub_nonpos.mpr h), ite_self, mul_zero,
        max_eq_left (sub_nonneg.mpr h)]
      exact mul_nonneg (sub_nonneg.mpr ha1) (by linarith [hy i])
    · have h' : 1 ≤ y i := le_of_not_ge h
      simp only [c, max_eq_right h', max_eq_left (sub_nonneg.mpr h'),
        max_eq_right (sub_nonpos.mpr h'), sub_zero, mul_one]
      split
      · linarith
      · simpa using sub_nonneg.mpr ha1
  have hpoint (i : Fin n) :
      max 1 (y i) - (stop (v i) + (1 - stop (v i)) * y i) ≤
        (1 - p) * max (1 - y i) 0 + p * c i := by
    by_cases h : y i ≤ 1
    · have hv1 : v i ≤ 1 := (hv i).2.trans (max_eq_left h).le
      simp only [stop, if_pos hv1, max_eq_left h, c, max_eq_right (sub_nonpos.mpr h),
        ite_self, mul_zero, add_zero, max_eq_left (sub_nonneg.mpr h)]
      ring_nf
      exact le_rfl
    · have h' : 1 ≤ y i := le_of_not_ge h
      by_cases hv1 : v i ≤ 1
      · have hca : a * max 1 (y i) ≤ 1 := (hv i).1.trans hv1
        simp only [stop, if_pos hv1, max_eq_right h', c, if_pos hca,
          max_eq_right (sub_nonpos.mpr h'), zero_add, mul_zero,
          max_eq_left (sub_nonneg.mpr h')]
        ring_nf
        exact le_rfl
      · have hc : 0 ≤ c i := by
          dsimp [c]
          split
          · exact le_max_right _ _
          · exact le_rfl
        simp only [stop, if_neg hv1, max_eq_right h', sub_zero, one_mul, zero_add,
          sub_self, max_eq_right (sub_nonpos.mpr h'), mul_zero]
        exact mul_nonneg hp.1 hc
  have hreg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpoint i) (hw i)
  have hpointSum :
      twoArrivalMaximum w y - twoArrivalReward w y stop v ≤ (1 - p) * A + p * C := by
    unfold twoArrivalMaximum twoArrivalReward
    simp only [mul_sub, mul_add, mul_left_comm (w _), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hreg ⊢
    exact hreg
  have hmax : twoArrivalMaximum w y = 1 + B := calc
    _ = ∑ i, w i * (1 + max (y i - 1) 0) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      by_cases h : y i ≤ 1
      · simp [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
        ring
    _ = _ := by simp [B, mul_add, Finset.sum_add_distrib, hw1]
  have hbound := (two_arrival_policy_bound ha ha1 hA1 hB hCB hcap).2.2.1
  change (1 + B) * twoArrivalCurve a ≤ 1 + B - ((1 - p) * A + p * C) at hbound
  rw [hmax] at hpointSum ⊢
  linarith only [hbound, hpointSum]

/-- A single stopping rule works for every realized first item and every quality
under the same finite second law. Averaging over an independent first law therefore
preserves the conditional ratio of expectations. -/
theorem two_arrival_conditional_policy {n : ℕ} (w y : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hy : ∀ i, 0 ≤ y i) :
    ∃ stop : ℝ → ℝ → ℝ, (∀ x v, 0 ≤ stop x v ∧ stop x v ≤ 1) ∧
      ∀ x a : ℝ, 0 ≤ x → 0 ≤ a → a ≤ 1 → ∀ v : Fin n → ℝ,
        (∀ i, a * max x (y i) ≤ v i ∧ v i ≤ max x (y i)) →
        (∑ i, w i * max x (y i)) * twoArrivalCurve a ≤
          ∑ i, w i * (stop x (v i) * x + (1 - stop x (v i)) * y i) := by
  classical
  have he (x : {x : ℝ // 0 < x}) := two_arrival_simultaneous_policy
    w (fun i => y i / x.val) hw hw1 (fun i => div_nonneg (hy i) x.property.le)
  choose f hf hguar using he
  let stop (x v : ℝ) := if hx : 0 < x then f ⟨x, hx⟩ (v / x) else 0
  refine ⟨stop, fun x v => ?_, fun x a hx ha ha1 v hv => ?_⟩
  · dsimp [stop]
    split
    · exact hf _ _
    · exact ⟨le_rfl, zero_le_one⟩
  rcases hx.eq_or_lt with rfl | hx
  · have hg : twoArrivalCurve a ≤ 1 :=
      (min_le_right _ _).trans (by norm_num : (3 / 4 : ℝ) ≤ 1)
    simpa [stop, max_eq_right (hy _)] using
      mul_le_of_le_one_right (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hy i)) hg
  · have hscale (i : Fin n) : x * max 1 (y i / x) = max x (y i) := by
      rw [mul_max_of_nonneg _ _ hx.le, mul_one, mul_div_cancel₀ _ hx.ne']
    have hadvice (i : Fin n) : a * max 1 (y i / x) ≤ v i / x ∧
        v i / x ≤ max 1 (y i / x) := by
      rw [le_div_iff₀ hx, div_le_iff₀ hx]
      simpa only [mul_assoc, mul_comm (max 1 (y i / x)) x, hscale] using hv i
    have h := mul_le_mul_of_nonneg_left (hguar ⟨x, hx⟩ a ha ha1 (fun i => v i / x) hadvice) hx.le
    rw [← mul_assoc] at h
    unfold twoArrivalMaximum twoArrivalReward at h
    simp only [Finset.mul_sum, mul_left_comm x (w _), hscale] at h
    simp only [stop, dif_pos hx]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    congr 1
    rw [mul_add, mul_left_comm x (1 - _), mul_div_cancel₀ _ hx.ne', mul_comm x]

/-- Integrating the conditional guarantee against the first finite law. The inner
weights are independent of the first value, while the advice may use both outcomes. -/
theorem two_arrival_independent_finite_policy {m n : ℕ} (u x : Fin m → ℝ) (w y : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hy : ∀ j, 0 ≤ y j) :
    ∃ stop : ℝ → ℝ → ℝ, (∀ z v, 0 ≤ stop z v ∧ stop z v ≤ 1) ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ v : Fin m → Fin n → ℝ,
        (∀ i j, a * max (x i) (y j) ≤ v i j ∧ v i j ≤ max (x i) (y j)) →
        (∑ i, u i * ∑ j, w j * max (x i) (y j)) * twoArrivalCurve a ≤
          ∑ i, u i * ∑ j, w j * (stop (x i) (v i j) * x i + (1 - stop (x i) (v i j)) * y j) := by
  obtain ⟨stop, hp, h⟩ := two_arrival_conditional_policy w y hw hw1 hy
  refine ⟨stop, hp, fun a ha ha1 v hv => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h (x i) a (hx i) ha ha1 (v i) (hv i)) (hu i)

/-- A quality guarantee in the finite two-arrival model, subject to simultaneous robustness.
The two guarantees quantify over advice for the same law and the same stopping rule. -/
def TwoArrivalGuarantee (a g : ℝ) : Prop :=
  ∀ (n : ℕ) (w y : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, 0 ≤ y i) →
    ∃ stop : ℝ → ℝ, (∀ v, 0 ≤ stop v ∧ stop v ≤ 1) ∧
      (∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ max 1 (y i)) →
        twoArrivalMaximum w y / 2 ≤ twoArrivalReward w y stop v) ∧
      (∀ v : Fin n → ℝ, (∀ i, a * max 1 (y i) ≤ v i ∧ v i ≤ max 1 (y i)) →
        twoArrivalMaximum w y * g ≤ twoArrivalReward w y stop v)

private theorem two_arrival_witness {a g e h : ℝ} (he : 0 < e) (he1 : e ≤ 1) (heh : e ≤ h)
    (hg : TwoArrivalGuarantee a g) :
    ∃ p ∈ Icc (0 : ℝ) 1,
      (1 - e + h) / 2 ≤ (1 - e) * p + (e * p + (1 - p) * h) ∧
      (a * h ≤ e → a ≤ 1 → (1 - e + h) * g ≤ (1 - e) * p + (e * p + (1 - p) * h)) ∧
      (a ≤ 1 → (1 - e + h) * g ≤ (1 - e) * p + h) := by
  let w : Fin 2 → ℝ := ![1 - e, e]
  let y : Fin 2 → ℝ := ![0, h / e]
  have hy1 : 1 ≤ h / e := (le_div_iff₀ he).2 (by simpa using heh)
  have hye : e * (h / e) = h := by field_simp
  obtain ⟨stop, hp, hrob, hquality⟩ := hg 2 w y
    (by intro i; fin_cases i <;> simp [w, he.le, sub_nonneg.mpr he1])
    (by simp [w, Fin.sum_univ_two])
    (by intro i; fin_cases i <;> simp [y, show 0 ≤ h / e by linarith])
  let v : Fin 2 → ℝ := ![1, 1]
  let perfect : Fin 2 → ℝ := ![1, h / e]
  have hmax : twoArrivalMaximum w y = 1 - e + h := by
    simp [twoArrivalMaximum, w, y, Fin.sum_univ_two, max_eq_right hy1, hye]
  have hconst : twoArrivalReward w y stop v =
      (1 - e) * stop 1 + (e * stop 1 + (1 - stop 1) * h) := by
    simp only [twoArrivalReward, Fin.sum_univ_two, w, y, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    rw [mul_add, mul_left_comm e, hye]
  have hperfect : twoArrivalReward w y stop perfect ≤ (1 - e) * stop 1 + h := by
    simp only [twoArrivalReward, Fin.sum_univ_two, w, y, perfect, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    rw [mul_add, mul_left_comm e, hye]
    linarith [mul_nonneg (hp (h / e)).1 (sub_nonneg.mpr heh)]
  refine ⟨stop 1, hp 1, ?_, ?_, ?_⟩
  · rw [← hmax, ← hconst]
    apply hrob
    intro i
    fin_cases i <;> simp [v, y, hy1]
  · intro hae ha1
    rw [← hmax, ← hconst]
    apply hquality
    intro i
    fin_cases i
    · simpa [v, y] using ha1
    · have hh : a * (h / e) ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ he, one_mul]
        exact hae
      simpa [v, y, max_eq_right hy1, hy1] using hh
  · intro ha1
    rw [← hmax]
    refine (hquality perfect ?_).trans hperfect
    intro i
    fin_cases i
    · simpa [perfect, y] using ha1
    · simpa [perfect, y, max_eq_right hy1] using
        mul_le_mul_of_nonneg_right ha1 (show 0 ≤ h / e by linarith)

private theorem known_quality_upper {a g : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hg : TwoArrivalGuarantee a g) : g ≤ 1 / (2 - a) := by
  have witness (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hae : a ≤ e) :
      (2 - e) * g ≤ 1 := by
    obtain ⟨p, _, _, h, _⟩ := two_arrival_witness he he1 he1 hg
    have h' := h (by simpa using hae) ha1
    linarith only [show (1 - e) * p + (e * p + (1 - p) * 1) = 1 by ring, h']
  apply (le_div_iff₀ (by linarith : 0 < 2 - a)).2
  rw [mul_comm]
  rcases ha.eq_or_lt with rfl | ha
  · have hlim : Tendsto (fun e : ℝ => -((2 - e) * g)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (-((2 - 0) * g))) :=
      (by fun_prop : Continuous (fun e : ℝ => -((2 - e) * g))).continuousAt.continuousWithinAt
    have h := ge_of_tendsto hlim (b := -1) <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with e he he1
      have he' : 0 < e := he
      have he1' : e < 1 := he1
      linarith only [witness e he' he1'.le he'.le]
    linarith
  · exact witness a ha ha1 le_rfl

private theorem perfect_advice_upper {a g : ℝ} (ha1 : a ≤ 1)
    (hg : TwoArrivalGuarantee a g) : g ≤ 3 / 4 := by
  let f (t : ℝ) := 1 + t + (1 - t ^ 2) * ((1 + t) / 2) - (2 + t - t ^ 2) * g
  have hlim : Tendsto f (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (f 0)) :=
    (by dsimp [f]; fun_prop : Continuous f).continuousAt.continuousWithinAt
  have h := ge_of_tendsto hlim (b := 0) <| by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht ht1
    have ht0 : 0 < t := ht
    have ht1' : t < 1 := ht1
    have hts : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1'.le)]
    obtain ⟨p, _, hrob, _, hperf⟩ :=
      two_arrival_witness (show 0 < t ^ 2 by positivity) hts
        (show t ^ 2 ≤ 1 + t by linarith) hg
    have hp : p ≤ (1 + t) / 2 := by
      apply le_of_mul_le_mul_left ?_ ht0
      linarith only [hrob, show
        (1 - t ^ 2) * p + (t ^ 2 * p + (1 - p) * (1 + t)) = 1 + t - p * t by ring]
    change 0 ≤ 1 + t + (1 - t ^ 2) * ((1 + t) / 2) - (2 + t - t ^ 2) * g
    linarith only [hperf ha1, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hts)]
  norm_num [f] at h
  linarith

/-- The simultaneous robustness and quality requirements for two independent finite
arrivals. The rule can use the observed first value and advice. -/
def IndependentTwoArrivalGuarantee (a g : ℝ) : Prop :=
  ∀ (m n : ℕ) (u x : Fin m → ℝ) (w y : Fin n → ℝ),
    (∀ i, 0 ≤ u i) → (∑ i, u i = 1) → (∀ i, 0 ≤ x i) →
    (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, 0 ≤ y j) →
    ∃ stop : ℝ → ℝ → ℝ, (∀ z v, 0 ≤ stop z v ∧ stop z v ≤ 1) ∧
      let R (v : Fin m → Fin n → ℝ) := ∑ i, u i * ∑ j, w j *
        (stop (x i) (v i j) * x i + (1 - stop (x i) (v i j)) * y j)
      let P := ∑ i, u i * ∑ j, w j * max (x i) (y j)
      (∀ v : Fin m → Fin n → ℝ,
        (∀ i j, 0 ≤ v i j ∧ v i j ≤ max (x i) (y j)) → P * (1 / 2) ≤ R v) ∧
      (∀ v : Fin m → Fin n → ℝ,
        (∀ i j, a * max (x i) (y j) ≤ v i j ∧ v i j ≤ max (x i) (y j)) → P * g ≤ R v)

private theorem normalize_independent_guarantee {a g : ℝ}
    (h : IndependentTwoArrivalGuarantee a g) : TwoArrivalGuarantee a g := by
  intro n w y hw hw1 hy
  obtain ⟨stop, hp, hr, hq⟩ := h 1 n (fun _ => 1) (fun _ => 1) w y
    (fun _ => zero_le_one) (by simp) (fun _ => zero_le_one) hw hw1 hy
  refine ⟨stop 1, hp 1, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [twoArrivalMaximum, twoArrivalReward, Fin.sum_univ_one, div_eq_mul_inv] using
      hr (fun _ => v) (fun _ => hv)
  · simpa [twoArrivalMaximum, twoArrivalReward, Fin.sum_univ_one] using
      hq (fun _ => v) (fun _ => hv)

/-- Sharp minimax curve for two independent finite arrivals. The upper witnesses have
a deterministic first item and a Bernoulli second item. -/
theorem two_arrival_minimax_curve {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    IsGreatest {g | IndependentTwoArrivalGuarantee a g} (min (1 / (2 - a)) (3 / 4)) := by
  constructor
  · intro m n u x w y hu _ hx hw hw1 hy
    obtain ⟨stop, hp, hguar⟩ := two_arrival_independent_finite_policy u x w y hu hx hw hw1 hy
    refine ⟨stop, hp, fun v hv => ?_, hguar a ha ha1⟩
    have h0 : twoArrivalCurve 0 = 1 / 2 := by norm_num [twoArrivalCurve, min_eq_left]
    simpa only [h0] using hguar 0 le_rfl zero_le_one v (by simpa using hv)
  · intro g hg
    have hn := normalize_independent_guarantee hg
    exact le_min (known_quality_upper ha ha1 hn) (perfect_advice_upper ha1 hn)

/-- Radical branch parameter for the three-quarter threshold. -/
noncomputable def radicalParameter (a : ℝ) : ℝ :=
  (8 * a - 6 + √((6 - 8 * a) ^ 2 + 12 * a)) / 6

/-- Lower envelope established by the bounded-tail and logarithmic-loss arguments. -/
noncomputable def threeQuarterLower (a : ℝ) : ℝ :=
  max ((2 + radicalParameter a) / 4) (3 * a ^ (1 / 3 : ℝ) / 4)

private theorem radical_certificate {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ radicalParameter a ∧ radicalParameter a ≤ a ∧
      3 * radicalParameter a ^ 2 + (6 - 8 * a) * radicalParameter a - a = 0 := by
  let D := (6 - 8 * a) ^ 2 + 12 * a
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsq := Real.sq_sqrt hD
  have hlow : 6 - 8 * a ≤ √D := by
    by_contra! h
    have hs : 0 ≤ √D := Real.sqrt_nonneg _
    have h' := mul_pos (sub_pos.mpr h) (show 0 < 6 - 8 * a + √D by linarith)
    dsimp [D] at hsq
    nlinarith only [h', hsq, ha]
  have hhigh : √D ≤ 6 - 2 * a := by
    by_contra! h
    have h' := mul_pos (sub_pos.mpr h) (show 0 < √D + (6 - 2 * a) by
      linarith [Real.sqrt_nonneg D])
    dsimp [D] at hsq
    nlinarith only [h', hsq, mul_nonneg ha (sub_nonneg.mpr ha1)]
  change 0 ≤ (8 * a - 6 + √D) / 6 ∧ (8 * a - 6 + √D) / 6 ≤ a ∧ _
  refine ⟨by linarith, by linarith, ?_⟩
  change 3 * ((8 * a - 6 + √D) / 6) ^ 2 +
    (6 - 8 * a) * ((8 * a - 6 + √D) / 6) - a = 0
  dsimp [D] at hsq
  nlinarith only [hsq]

/-- The radical branch improves strictly on the cubic bound in the interior. -/
theorem radical_strictly_improves_cubic {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    a ^ 3 < radicalParameter a := by
  let b := radicalParameter a
  have hb := (radical_certificate ha.le ha1.le).2.2
  have hcoef : 0 ≤ 6 * b + (6 - 8 * a) := by
    dsimp [b, radicalParameter]
    linarith [Real.sqrt_nonneg ((6 - 8 * a) ^ 2 + 12 * a)]
  have hpoly : 3 * (a ^ 3) ^ 2 + (6 - 8 * a) * a ^ 3 - a < 0 := by
    have hquartic : 0 < 13 / 16 - (a - 1 / 2) / 4 +
        (a - 1 / 2) ^ 2 * (1 / 4 + 6 * a + 3 * a ^ 2) :=
      add_pos_of_pos_of_nonneg (by linarith) (by positivity)
    calc
      _ = -(a * (1 - a) * (13 / 16 - (a - 1 / 2) / 4 +
              (a - 1 / 2) ^ 2 * (1 / 4 + 6 * a + 3 * a ^ 2))) := by ring
      _ < 0 := neg_lt_zero.mpr (mul_pos (mul_pos ha (sub_pos.mpr ha1)) hquartic)
  by_contra! hab
  have hfactor := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 3 * (a ^ 3 - b) + (6 * b + (6 - 8 * a)) by linarith)
  change 3 * b ^ 2 + (6 - 8 * a) * b - a = 0 at hb
  linarith only [show
    (a ^ 3 - b) * (3 * (a ^ 3 - b) + (6 * b + (6 - 8 * a))) =
      (3 * (a ^ 3) ^ 2 + (6 - 8 * a) * a ^ 3 - a) -
        (3 * b ^ 2 + (6 - 8 * a) * b - a) by ring, hfactor, hpoly, hb]

/-- The bounded-law loss optimization, with `D` the hit welfare divided by the miss
probability and `r` the odds of hitting the lower level. -/
theorem bounded_threshold_loss {D r : ℝ} (hD : 0 ≤ D) (hD3 : D ≤ 3) (hr : 0 ≤ r) :
    r * (D - r) / (1 + r) ≤ (√(1 + D) - 1) ^ 2 ∧
      (√(1 + D) - 1) ^ 2 ≤ D / 3 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + D by linarith)
  have hz : 0 ≤ √(1 + D) := Real.sqrt_nonneg _
  have h1 : 1 ≤ √(1 + D) := by
    by_contra! h
    nlinarith only [hs, hD, mul_pos (sub_pos.mpr h) (show 0 < 1 + √(1 + D) by linarith)]
  have h2 : √(1 + D) ≤ 2 := by
    by_contra! h
    nlinarith only [hs, hD3,
      mul_pos (sub_pos.mpr h) (show 0 < 2 + √(1 + D) by linarith)]
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < 1 + r)]
    nlinarith only [sq_nonneg (1 + r - √(1 + D)), hs,
      congrArg (fun z : ℝ => r * z) hs]
  · nlinarith only [hs,
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- The algebraic welfare budget for outcomes on which both colors occur. -/
theorem two_color_welfare_bound {W H Q : ℝ} (hW : 0 ≤ W) (hWH : W ≤ H)
    (hQ : 0 ≤ Q) (hH : H ≤ 3 * Q) (hbudget : 4 * Q * W ≤ (H - W) ^ 2) :
    W ≤ (√(Q + H) - √Q) ^ 2 ∧ W ≤ H / 3 := by
  have hH0 : 0 ≤ H := hW.trans hWH
  have hsQ := Real.sq_sqrt hQ
  have hsW := Real.sq_sqrt hW
  have hsH := Real.sq_sqrt (add_nonneg hQ hH0)
  have hroot (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
    by_contra! h'
    nlinarith only [h, mul_pos (sub_pos.mpr h') (show 0 < x + y by linarith)]
  have hcross : 2 * √Q * √W ≤ H - W := by
    apply hroot _ _ (by positivity) (sub_nonneg.mpr hWH)
    calc
      (2 * √Q * √W) ^ 2 = 4 * (√Q) ^ 2 * (√W) ^ 2 := by ring
      _ ≤ _ := by simpa only [hsQ, hsW] using hbudget
  have hsum : √Q + √W ≤ √(Q + H) := by
    apply hroot _ _ (by positivity) (by positivity)
    nlinarith only [hcross, hsH, hsQ, hsW]
  refine ⟨?_, ?_⟩
  · have hdiff : √W ≤ √(Q + H) - √Q := by linarith
    calc
      W = (√W) ^ 2 := hsW.symm
      _ ≤ _ := by gcongr
  · rcases hH0.eq_or_lt with h | h
    · linarith
    have hpol : 0 ≤ (H / 3 - W) * (3 * H - W) := by
      nlinarith only [hbudget, mul_nonneg hW (sub_nonneg.mpr hH)]
    have hpos : 0 < 3 * H - W := by linarith
    have h := nonneg_of_mul_nonneg_left hpol hpos
    linarith

/-- The weighted Jensen step for the logarithmic losses of the threshold policy. -/
theorem logarithmic_loss_bound {n : ℕ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (w d : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hd : ∑ i, w i * d i ≤ 1 / 3) :
    a ^ (1 / 3 : ℝ) ≤ ∑ i, w i * a ^ (d i) := by
  have hj := (convexOn_rpow_left ha).map_sum_le (t := Finset.univ)
    (w := w) (p := d) (fun i _ => hw i) hw1 (fun _ _ => mem_univ _)
  have hmono : a ^ (1 / 3 : ℝ) ≤ a ^ (∑ i, w i * d i) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (Real.log_nonpos ha.le ha1))
  exact hmono.trans (by simpa only [smul_eq_mul] using hj)

/-- Combine the bounded-tail estimates and the weighted logarithmic loss bound.
`H₀` and `H₁` partition the welfare on base hits and `P` is total maximum welfare. -/
theorem three_quarter_improved_lower {n : ℕ} {a P H₀ H₁ R : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hP : 0 < P) (hH : H₀ + H₁ = 3 * P / 4)
    (hboundedTail : (2 + radicalParameter a) / 3 * H₀ +
      (1 - (1 - a) * (3 * radicalParameter a) / (a + 3 * radicalParameter a)) * H₁ ≤ R)
    (w d : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hd : ∑ i, w i * d i ≤ 1 / 3)
    (hlog : (H₀ + H₁) * (∑ i, w i * a ^ (d i)) ≤ R) :
    threeQuarterLower a ≤ R / P := by
  obtain ⟨hb, _, hq⟩ := radical_certificate ha.le ha1
  have hden : 0 < a + 3 * radicalParameter a := by positivity
  have hbalance : 1 - (1 - a) * (3 * radicalParameter a) / (a + 3 * radicalParameter a) =
      (2 + radicalParameter a) / 3 := by
    field_simp
    linarith only [hq]
  rw [hbalance, ← mul_add, hH] at hboundedTail
  have hcube := (mul_le_mul_of_nonneg_left (logarithmic_loss_bound ha ha1 w d hw hw1 hd)
    (show 0 ≤ H₀ + H₁ by rw [hH]; positivity)).trans hlog
  rw [hH] at hcube
  apply (le_div_iff₀ hP).2
  rw [threeQuarterLower, max_mul_of_nonneg _ _ hP.le]
  exact max_le (by linarith only [hboundedTail]) (by linarith only [hcube])

private theorem cube_cuberoot {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

/-- Exact comparison at prediction quality one half. -/
theorem three_quarter_half_quality : 3 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) > 17 / 32 := by
  let u := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu3 : u ^ (3 : ℕ) = 2 := cube_cuberoot (by norm_num)
  have h : u < 24 / 17 := by
    by_contra! h
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 24 / 17) h 3
    rw [hu3] at h3
    norm_num at h3
  change 17 / 32 < 3 / (4 * u)
  exact (lt_div_iff₀ (by positivity)).2 (by linarith)

/-- The half-quality branches in closed form, with a strict improvement over the
earlier lower bound. -/
theorem three_quarter_half_lower :
    threeQuarterLower (1 / 2) =
      max ((10 + √10) / 24) (3 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ))) ∧
      17 / 32 < threeQuarterLower (1 / 2) := by
  have hrad : (2 + radicalParameter (1 / 2)) / 4 = (10 + √10) / 24 := by
    norm_num [radicalParameter]; ring
  have hc : 3 * (1 / 2 : ℝ) ^ (1 / 3 : ℝ) / 4 = 3 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    have hp : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    field_simp
  unfold threeQuarterLower
  rw [hrad, hc]
  exact ⟨rfl, three_quarter_half_quality.trans_le (le_max_right _ _)⟩

/-- Ordinary-threshold endpoint of the three-quarter policy. -/
theorem three_quarter_zero_quality {q : ℝ} (hq : 0 < q) :
    1 / 2 ≤ 3 * q / 4 + (1 - q) ^ 2 / (4 * q) := by
  have h : (1 / 2 : ℝ) - 3 * q / 4 ≤ (1 - q) ^ 2 / (4 * q) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * q)).2
    nlinarith only [sq_nonneg (2 * q - 1)]
  linarith only [h]

/-- Algebraic witness for the linear upper bound. With baseline `1-e`, middle
success probability one half, and high value `1/a`, the high success probability
has odds `a * (2-3e)/2`. The threshold is one and loses only on a double success. -/
theorem three_quarter_linear_witness {a e p : ℝ} (ha : 0 < a)
    (he : e < 1) (hp1 : p < 1)
    (hodds : p / (1 - p) = a * (2 - 3 * e) / 2) :
    let H := p / a + (1 - p) / 2
    let P := H + (1 - e) * (1 - p) / 2
    H = 3 * P / 4 ∧
      (H - (1 / a - 1) * p / 2) / P = 3 / 4 - (1 - a) * (2 - 3 * e) / (8 * (1 - e)) := by
  dsimp
  have hoa : 0 < 1 - p := sub_pos.mpr hp1
  have he1 : 0 < 1 - e := sub_pos.mpr he
  have hp_a : p / a = (2 - 3 * e) * (1 - p) / 2 := by
    apply (div_eq_iff ha.ne').2
    rw [div_eq_iff hoa.ne'] at hodds
    linarith only [hodds, show
      (2 - 3 * e) * (1 - p) / 2 * a = a * (2 - 3 * e) / 2 * (1 - p) by ring]
  have hH : p / a + (1 - p) / 2 = 3 * ((1 - e) * (1 - p) / 2) := by
    rw [hp_a]
    ring
  have hP : p / a + (1 - p) / 2 + (1 - e) * (1 - p) / 2 = 2 * (1 - e) * (1 - p) := by
    rw [hH]
    ring
  have hloss : (1 / a - 1) * p / 2 = (1 - a) * ((2 - 3 * e) * (1 - p) / 2) / 2 := by
    rw [← hp_a, sub_mul, sub_mul, one_mul, one_mul, mul_div_cancel₀ _ ha.ne']
    ring
  constructor
  · rw [hP, hH]
    ring
  · rw [hP, hH, hloss]
    field_simp [hoa.ne', he1.ne']
    ring

/-- The normalized finite upper witnesses tend to the line `(2+a)/4`. -/
theorem three_quarter_linear_witness_limit (a : ℝ) :
    Tendsto (fun e : ℝ => 3 / 4 - (1 - a) * (2 - 3 * e) / (8 * (1 - e)))
      (𝓝[Ioi 0] 0) (𝓝 ((2 + a) / 4)) := by
  let f (e : ℝ) := 3 / 4 - (1 - a) * (2 - 3 * e) / (8 * (1 - e))
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop (disch := norm_num)
  have h0 : f 0 = (2 + a) / 4 := by dsimp [f]; ring
  simpa only [ContinuousWithinAt, h0] using
    (hc.continuousWithinAt : ContinuousWithinAt f (Ioi 0) 0)

/-- The cube-root lower bound is within a quadratic remainder of the linear upper bound. -/
theorem three_quarter_linear_expansion {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ (2 + a) / 4 - 3 * a ^ (1 / 3 : ℝ) / 4 ∧
      (2 + a) / 4 - 3 * a ^ (1 / 3 : ℝ) / 4 ≤ 3 / 4 * (1 - a) ^ 2 := by
  let y := a ^ (1 / 3 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg ha _
  have hy1 : y ≤ 1 := Real.rpow_le_one ha ha1 (by norm_num)
  have hy3 : y ^ (3 : ℕ) = a := cube_cuberoot ha
  have hya : a ≤ y := by
    rw [← hy3]
    nlinarith only [mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy1)) (by positivity : 0 ≤ 1 + y)]
  have heq : (2 + a) / 4 - 3 * y / 4 = (1 - y) ^ 2 * (y + 2) / 4 := by rw [← hy3]; ring
  change 0 ≤ (2 + a) / 4 - 3 * y / 4 ∧
    (2 + a) / 4 - 3 * y / 4 ≤ 3 / 4 * (1 - a) ^ 2
  rw [heq]
  constructor
  · positivity
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hy1) (show 1 - y ≤ 1 - a by linarith) 2
    nlinarith only [hsq, mul_nonneg (sq_nonneg (1 - y)) (sub_nonneg.mpr hy1)]

/-- Every curve between the proved cube-root lower bound and the linear upper bound
has left derivative one quarter at perfect advice. -/
theorem three_quarter_left_derivative {f : ℝ → ℝ} (hf : f 1 = 3 / 4)
    (h : ∀ a ∈ Ioo (0 : ℝ) 1, 3 * a ^ (1 / 3 : ℝ) / 4 ≤ f a ∧ f a ≤ (2 + a) / 4) :
    HasDerivWithinAt f (1 / 4) (Iio 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun a : ℝ => 1 / 4 + 3 / 4 * (1 - a)) (𝓝[<] 1) (𝓝 (1 / 4)) by
      have hc : ContinuousWithinAt (fun a : ℝ => 1 / 4 + 3 / 4 * (1 - a)) (Iio 1) 1 :=
        (by fun_prop : Continuous (fun a : ℝ => 1 / 4 + 3 / 4 * (1 - a))).continuousAt.continuousWithinAt
      simpa [ContinuousWithinAt] using hc) ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with a ha ha0
    have ha1 : a < 1 := ha
    have ha0' : 0 < a := ha0
    have hi := h a ⟨ha0', ha1⟩
    have hs := (three_quarter_linear_expansion ha0'.le ha1.le).2
    rw [slope_def_field, hf]
  · rw [le_div_iff_of_neg (sub_neg.mpr ha1)]
    linarith only [hi.2]
  · rw [div_le_iff_of_neg (sub_neg.mpr ha1)]
    nlinarith only [hi.1, hs]

/-- The uniform-order guarantee at horizon `n`. -/
noncomputable def secretaryCurve (a : ℝ) (n : ℕ) : ℝ := a + (1 - a) / (n : ℝ)

/-- The average of the eligible values is the payoff from a uniformly random first eligible
item. One maximal item suffices for the stated lower bound. -/
theorem secretary_eligible_average {a M : ℝ} {m n : ℕ} (ha : a ≤ 1)
    (hM : 0 ≤ M) (hmn : m ≤ n) (y : Fin m → ℝ) (heligible : ∀ i, a * M ≤ y i)
    (j : Fin m) (hj : y j = M) :
    secretaryCurve a n * M ≤ (∑ i, y i) / (m : ℝ) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hsum : (1 - a) * M ≤ ∑ i, (y i - a * M) := by
    calc
      (1 - a) * M = y j - a * M := by rw [hj]; ring
      _ ≤ _ := Finset.single_le_sum (fun i _ => sub_nonneg.mpr (heligible i)) (Finset.mem_univ j)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hcurve : secretaryCurve a n ≤ secretaryCurve a m := by
    unfold secretaryCurve
    exact add_le_add_right (div_le_div_of_nonneg_left (sub_nonneg.mpr ha) hm hmn') _
  refine (mul_le_mul_of_nonneg_right hcurve hM).trans ((le_div_iff₀ hm).2 ?_)
  unfold secretaryCurve
  calc
    (a + (1 - a) / (m : ℝ)) * M * (m : ℝ) =
        (m : ℝ) * (a * M) + (1 - a) * M := by field_simp
    _ ≤ _ := by linarith only [hsum]

/-- Probability that a specified item is the first positive item in a uniform order.
In the successor step it is first with probability `1/(n+1)`. Otherwise one of the
other `n` items is first, and a failure leaves a uniform order on the remainder. -/
noncomputable def uniformFirstPositive (e : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ((1 - e) + e * (n : ℝ) * uniformFirstPositive e n) / (n + 1 : ℝ)

private theorem uniformFirstPositive_mass (e : ℝ) (n : ℕ) :
    (n : ℝ) * uniformFirstPositive e n = 1 - e ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, uniformFirstPositive, pow_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hn, mul_assoc, ih]
    ring

/-- Closed form for the uniform-order recurrence, including the zero-horizon convention. -/
theorem secretary_uniform_order_recurrence (e : ℝ) (n : ℕ) :
    uniformFirstPositive e n = (1 - e ^ n) / (n : ℝ) := by
  cases n with
  | zero => simp [uniformFirstPositive]
  | succ n =>
    apply (eq_div_iff (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)).2
    rw [mul_comm, uniformFirstPositive_mass]

/-- The finite prophet-secretary witness with one high candidate and `n` middle
candidates. All candidates independently fail with probability `e`. -/
noncomputable def secretaryWitness (a e : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * a + 1) * uniformFirstPositive e (n + 1) /
    (1 - e + a * e * (1 - e ^ n))

/-- Exact finite witness and its limit as the failure probability vanishes. -/
theorem secretary_witness_formula (a : ℝ) (n : ℕ) :
    (∀ e : ℝ, secretaryWitness a e n =
      (secretaryCurve a (n + 1) * (1 - e ^ (n + 1))) / (1 - e + a * e * (1 - e ^ n))) ∧
    Tendsto (fun e : ℝ => secretaryWitness a e n) (𝓝[Ioi 0] 0)
      (𝓝 (secretaryCurve a (n + 1))) := by
  have hform (e : ℝ) :
      secretaryWitness a e n =
        (secretaryCurve a (n + 1) * (1 - e ^ (n + 1))) / (1 - e + a * e * (1 - e ^ n)) := by
    rw [secretaryWitness, secretary_uniform_order_recurrence]
    congr 1
    rw [secretaryCurve, Nat.cast_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  refine ⟨hform, ?_⟩
  simp_rw [hform]
  have hnum : Continuous (fun e : ℝ => secretaryCurve a (n + 1) * (1 - e ^ (n + 1))) := by
    fun_prop
  have hden : Continuous (fun e : ℝ => 1 - e + a * e * (1 - e ^ n)) := by fun_prop
  have hc : ContinuousWithinAt (fun e : ℝ =>
      secretaryCurve a (n + 1) * (1 - e ^ (n + 1)) / (1 - e + a * e * (1 - e ^ n)))
      (Ioi 0) 0 :=
    hnum.continuousAt.continuousWithinAt.div hden.continuousAt.continuousWithinAt (by simp)
  simpa only [ContinuousWithinAt, zero_pow (Nat.succ_ne_zero n), sub_zero, mul_one,
    mul_zero, zero_mul, add_zero, div_one] using hc

/-- At a fixed horizon the heterogeneous uniform-order witnesses prohibit any
exact-consistency guarantee above the secretary curve. -/
theorem secretary_adversarial_upper {a g : ℝ} {n : ℕ}
    (h : ∀ e : ℝ, 0 < e → e < 1 → g ≤ secretaryWitness a e n) :
    g ≤ secretaryCurve a (n + 1) := by
  refine ge_of_tendsto (secretary_witness_formula a n).2 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with e he he1
  exact h e he he1

/-- On a positive-weight perfect-advice path with a unique positive item, any probability
of missing that item creates positive loss. The acceptance constraint transfers to any
path with the same advice and observed prefix. -/
theorem perfect_consistency_forces_acceptance {w x p L : ℝ} (hw : 0 < w) (hx : 0 < x)
    (hp : p ≤ 1) (hL : 0 ≤ L) (hperfect : w * x * (1 - p) + L = 0) : p = 1 := by
  by_contra h
  have h' := mul_pos (mul_pos hw hx) (sub_pos.mpr (lt_of_le_of_ne hp h))
  linarith

/-- Expected reward of the forced first-positive policy on `n` i.i.d. ternary draws.
The zero probability is `q`, the unit-value probability is `p`, and the remaining
probability belongs to the middle value `a`. -/
noncomputable def iidFirstPositive (a q p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => p + a * (1 - q - p) + q * iidFirstPositive a q p n

/-- Expected maximum from the probabilities of no high value and no positive value. -/
noncomputable def iidMaximum (a q p : ℝ) (n : ℕ) : ℝ :=
  1 - (1 - p) ^ n + a * ((1 - p) ^ n - q ^ n)

/-- Verify the two recurrences and the exact finite i.i.d. witness ratio. -/
theorem iid_first_positive_recurrence {a q p : ℝ} (hq : q ≠ 1) (n : ℕ) :
    iidMaximum a q p 0 = 0 ∧
    iidMaximum a q p (n + 1) =
      p + (1 - q - p) * (1 - (1 - a) * (1 - p) ^ n) + q * iidMaximum a q p n ∧
    iidFirstPositive a q p n / iidMaximum a q p n =
      ((p + a * (1 - q - p)) * (1 - q ^ n) / (1 - q)) /
        (1 - (1 - p) ^ n + a * ((1 - p) ^ n - q ^ n)) := by
  refine ⟨by simp [iidMaximum], by simp only [iidMaximum, pow_succ]; ring, ?_⟩
  congr 1
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  apply (eq_div_iff hd).2
  induction n with
  | zero => simp [iidFirstPositive]
  | succ n ih =>
    rw [iidFirstPositive, pow_succ]
    calc
      _ = (p + a * (1 - q - p)) * (1 - q) +
          q * (iidFirstPositive a q p n * (1 - q)) := by ring
      _ = _ := by rw [ih]; ring

/-- Any simultaneous guarantee dominated by the exact-consistency i.i.d. witnesses at
all horizons is at most the quality. A fixed zero probability one half suffices. -/
theorem iid_adversarial_upper {a g : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hg1 : g ≤ 1)
    (hwitness : ∀ l : ℝ, 0 < l → l < 1 → a ≤ l → ∀ p : ℝ, 0 < p → p < 1 / 2 →
      ∀ n : ℕ, 0 < n →
        g ≤ iidFirstPositive l (1 / 2) p n / iidMaximum l (1 / 2) p n) :
    g ≤ a := by
  rcases ha1.eq_or_lt with rfl | ha1
  · exact hg1
  have hlbound (l : ℝ) (hl : 0 < l) (hl1 : l < 1) (hal : a ≤ l) : g ≤ l := by
    have hpbound (p : ℝ) (hp : 0 < p) (hp1 : p < 1 / 2) :
        g ≤ (p + l * (1 - 1 / 2 - p)) / (1 - 1 / 2) := by
      have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have hp' := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ 1 - p by linarith) (show 1 - p < 1 by linarith)
      have hnum : Tendsto (fun n : ℕ => (p + l * (1 - 1 / 2 - p)) *
          (1 - (1 / 2) ^ n) / (1 - 1 / 2)) atTop
          (𝓝 ((p + l * (1 - 1 / 2 - p)) / (1 - 1 / 2))) := by
        have hc (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
        simpa only [sub_zero, mul_one] using
          ((hc (p + l * (1 - 1 / 2 - p))).mul ((hc 1).sub hq)).div_const (1 - 1 / 2)
      have hden : Tendsto (fun n : ℕ => iidMaximum l (1 / 2) p n) atTop (𝓝 1) := by
        simpa only [iidMaximum, sub_zero, mul_zero, add_zero] using
          (tendsto_const_nhds.sub hp').add (tendsto_const_nhds.mul (hp'.sub hq))
      have hlim := hnum.div hden one_ne_zero
      have hbound := ge_of_tendsto hlim (b := g) <| by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have h := hwitness l hl hl1 hal p hp hp1 n hn
        rw [(iid_first_positive_recurrence (by norm_num : (1 / 2 : ℝ) ≠ 1) n).2.2] at h
        exact h
      simpa only [div_one] using hbound
    let f (p : ℝ) := (p + l * (1 - 1 / 2 - p)) / (1 - 1 / 2)
    have hlim : Tendsto f (𝓝[Ioi 0] 0) (𝓝 (f 0)) :=
      (by dsimp [f]; fun_prop : Continuous f).continuousAt.continuousWithinAt
    have h := ge_of_tendsto hlim (b := g) <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
        (by norm_num : (0 : ℝ) < 1 / 2))] with p hp hp1
      exact hpbound p hp hp1
    have hzero : f 0 = l := by dsimp [f]; ring
    simpa only [hzero] using h
  have hlim : Tendsto (fun l : ℝ => l) (𝓝[Ioi a] a) (𝓝 a) := nhdsWithin_le_nhds
  exact ge_of_tendsto hlim <| by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha1)] with l hl hl1
    have hal : a < l := hl
    exact hlbound l (ha.trans_lt hal) hl1 hal.le

/-- The secretary curve lies below one. A uniform-in-horizon i.i.d. guarantee with
perfect consistency is bounded above by the quality through the ternary witnesses. -/
theorem prophet_secretary_and_iid_bounds {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → a + (1 - a) / (n : ℝ) ≤ 1) ∧
    (∀ g : ℝ, g ≤ 1 →
      (∀ l : ℝ, 0 < l → l < 1 → a ≤ l → ∀ p : ℝ, 0 < p → p < 1 / 2 →
        ∀ n : ℕ, 0 < n →
          g ≤ iidFirstPositive l (1 / 2) p n / iidMaximum l (1 / 2) p n) →
      g ≤ a) := by
  refine ⟨?_, fun g hg => iid_adversarial_upper ha ha1 hg⟩
  intro n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr ha1) zero_lt_one hn'
  linarith only [h]

namespace ThresholdCertificate

open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]

/-- The quadratic controlling both two-level inequalities. -/
def quad (k w x z : R) : R :=
  (w+k+2)*x^2 - (2*k+1)*x*z + k*z^2

theorem complete_square (k w x z : R) :
    4*(w+k+2)*quad k w x z =
      (2*(w+k+2)*x-(2*k+1)*z)^2 + (4*k*w+4*k-1)*z^2 := by
  unfold quad
  grind

section Ordered
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

private theorem square_nonneg (x : R) : 0 ≤ x^2 := by
  by_cases hx : 0 ≤ x
  · have h := Lean.Grind.OrderedRing.mul_nonneg hx hx
    grind
  · have hn : 0 ≤ -x := by grind
    have h := Lean.Grind.OrderedRing.mul_nonneg hn hn
    grind

theorem quad_nonneg (k w x z : R) (hk : 1 ≤ k) (hw : 0 ≤ w) :
    0 ≤ quad k w x z := by
  have hk0 : 0 ≤ k := by grind
  have hkw := Lean.Grind.OrderedRing.mul_nonneg hk0 hw
  have hco : 0 ≤ 4*k*w+4*k-1 := by grind
  have hs := Lean.Grind.OrderedRing.mul_nonneg hco (square_nonneg z)
  have ht := square_nonneg (2*(w+k+2)*x-(2*k+1)*z)
  have hi := complete_square k w x z
  have hprod : 0 ≤ 4*(w+k+2)*quad k w x z := by grind
  apply Classical.byContradiction
  intro hn
  have hn' : 0 < -quad k w x z := by grind
  have hp : 0 < 4*(w+k+2) := by grind
  have h := Lean.Grind.OrderedRing.mul_pos hp hn'
  grind

end Ordered

/-- Numerator of the cost after clearing its two positive denominators. -/
def costNum (k w s b : R) : R :=
  w*b*(1+b)+k*(w-b)*(w-s*b)

theorem unshifted_cost (k w s b : R) (hs : k*s = k+2) :
    costNum k w s b = quad k w b w := by
  unfold costNum quad
  grind

theorem shifted_cost (k w s b : R) (hs : k*s = k+2) :
    costNum k w s b - (2*w-s)*(1+b) = quad k w (b-1) (w-s) := by
  unfold costNum quad
  grind

theorem nonadjacent_slack (w s : R) :
    w*w-(2*w-s) = (w-1)^2+(s-1) := by grind

section OrderedPairs
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- Full adjacent-pair certificate with both positive denominators cleared. -/
theorem adjacent_pair_bound (k w s b h : R) (hk : 1 ≤ k) (hw : 0 ≤ w)
    (hs : k*s = k+2) (hh : 1 ≤ h) :
    (2*w-s)*(1+b) ≤ h*costNum k w s b := by
  have hc : 0 ≤ costNum k w s b := by
    rw [unshifted_cost k w s b hs]
    exact quad_nonneg k w b w hk hw
  have hu := shifted_cost k w s b hs
  have hq := quad_nonneg k w (b-1) (w-s) hk hw
  have hm := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ h-1 by grind) hc
  grind

theorem nonadjacent_pair_bound (w s d : R) (hw : 0 ≤ w)
    (hs : 1 ≤ s) (hd : w ≤ d) : 2*w-s ≤ w*d := by
  have he := nonadjacent_slack w s
  have hq := square_nonneg (w-1)
  have hm := Lean.Grind.OrderedRing.mul_nonneg hw (show 0 ≤ d-w by grind)
  grind

end OrderedPairs
end ThresholdCertificate

#print axioms two_arrival_policy_bound
#print axioms two_arrival_simultaneous_policy
#print axioms two_arrival_conditional_policy
#print axioms two_arrival_independent_finite_policy
#print axioms two_arrival_minimax_curve
#print axioms radical_strictly_improves_cubic
#print axioms bounded_threshold_loss
#print axioms two_color_welfare_bound
#print axioms logarithmic_loss_bound
#print axioms three_quarter_improved_lower
#print axioms three_quarter_half_quality
#print axioms three_quarter_half_lower
#print axioms three_quarter_zero_quality
#print axioms three_quarter_linear_witness
#print axioms three_quarter_linear_witness_limit
#print axioms three_quarter_linear_expansion
#print axioms three_quarter_left_derivative
#print axioms secretary_eligible_average
#print axioms secretary_uniform_order_recurrence
#print axioms secretary_witness_formula
#print axioms secretary_adversarial_upper
#print axioms perfect_consistency_forces_acceptance
#print axioms iid_first_positive_recurrence
#print axioms iid_adversarial_upper
#print axioms prophet_secretary_and_iid_bounds

#print axioms ThresholdCertificate.complete_square
#print axioms ThresholdCertificate.quad_nonneg
#print axioms ThresholdCertificate.unshifted_cost
#print axioms ThresholdCertificate.shifted_cost
#print axioms ThresholdCertificate.nonadjacent_slack
#print axioms ThresholdCertificate.adjacent_pair_bound
#print axioms ThresholdCertificate.nonadjacent_pair_bound

end ProphetConservative
