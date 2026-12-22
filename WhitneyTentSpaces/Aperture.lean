import WhitneyTentSpaces.Stopping

/-! # Change of aperture for sequences indexed by dyadic cubes

If every cube `Q` contains a measurable set `E_Q` of comparable volume, then the functional with the
sets `E_Q` controls the functional with dilated cubes in `L^p`, for `0 < p ≤ q ≤ ∞`. -/

open MeasureTheory ENNReal Set

namespace WhitneyTentSpaces

variable {n : ℕ}

/-- The cubes which are filled by the level set `{B > 2^k}` in a proportion larger than `1/(2A)`. -/
def densityFam (A : ℝ≥0∞) (B : Space n → ℝ≥0∞) (k : ℤ) : Set (Cube n) :=
  {Q | volume (carrier Q) < 2 * A * volume (carrier Q ∩ {x | (2 : ℝ≥0∞) ^ k < B x})}

theorem densityFam_antitone (A : ℝ≥0∞) (B : Space n → ℝ≥0∞) : Antitone (densityFam A B) := by
  intro k l hkl Q hQ
  refine lt_of_lt_of_le (show volume (carrier Q)
    < 2 * A * volume (carrier Q ∩ {x | (2 : ℝ≥0∞) ^ l < B x}) from hQ) ?_
  gcongr 2 * A * volume (carrier Q ∩ ?_)
  intro x hx
  exact lt_of_le_of_lt (ENNReal.zpow_le_of_le one_le_two hkl) hx

/-- A set of large proportion in `Q` is not exhausted by a level set of small density in `Q`. -/
theorem volume_le_two_mul_diff {A : ℝ≥0∞} (hA0 : A ≠ 0) (hA : A ≠ ∞) {Q : Cube n}
    {E O : Set (Space n)} (hEQ : E ⊆ carrier Q) (hO : MeasurableSet O)
    (hvol : volume (carrier Q) ≤ A * volume E)
    (h : 2 * A * volume (carrier Q ∩ O) ≤ volume (carrier Q)) :
    volume E ≤ 2 * volume (E \ O) := by
  have hEt : volume E ≠ ∞ := ne_top_of_le_ne_top (volume_carrier_ne_top Q) (measure_mono hEQ)
  have h1 : A * (2 * volume (E ∩ O)) ≤ A * volume E := by
    calc A * (2 * volume (E ∩ O)) = 2 * A * volume (E ∩ O) := by ring
      _ ≤ 2 * A * volume (carrier Q ∩ O) := by gcongr
      _ ≤ _ := h.trans hvol
  have h2 : 2 * volume (E ∩ O) ≤ volume E := (ENNReal.mul_le_mul_iff_right hA0 hA).1 h1
  have h3 : volume (E ∩ O) + volume (E \ O) = volume E := measure_inter_add_diff E hO
  have h4 : volume E + volume E ≤ volume E + 2 * volume (E \ O) := by
    calc volume E + volume E = 2 * volume (E ∩ O) + 2 * volume (E \ O) := by
          rw [← mul_add, h3, two_mul]
      _ ≤ _ := by gcongr
  exact (ENNReal.add_le_add_iff_left hEt).1 h4

section Class

variable {q : ℝ≥0∞} {K : ℝ} {A : ℝ≥0∞} {U : Cube n → ℝ≥0∞} {E : Cube n → Set (Space n)}

/-- The `L^q`-estimate for a single stopping class. -/
theorem nrm_cls_le (h0 : q ≠ 0) (hK : 0 ≤ K) (hA0 : A ≠ 0) (hA : A ≠ ∞)
    (hE : ∀ Q, MeasurableSet (E Q)) (hEQ : ∀ Q, E Q ⊆ carrier Q)
    (hvol : ∀ Q, volume (carrier Q) ≤ A * volume (E Q)) (i : ℤ × Cube n) :
    nrm q volume (sq q (near K) ((cls (densityFam A (sq q E U)) i).indicator U))
      ≤ (2 * A * ENNReal.ofReal ((2 * K) ^ n)) ^ q.toReal⁻¹ * 2 ^ (i.1 + 1)
        * volume (carrier i.2) ^ q.toReal⁻¹ := by
  classical
  set B := sq q E U with hB
  have hBm : Measurable B := measurable_sq q hE U
  set O := {x | (2 : ℝ≥0∞) ^ (i.1 + 1) < B x} with hOdef
  have hO : MeasurableSet O := measurableSet_lt measurable_const hBm
  set C := cls (densityFam A B) i with hC
  have hkey : ∀ Q ∈ C, volume (E Q) ≤ 2 * volume (E Q \ O) := fun Q hQ =>
    volume_le_two_mul_diff hA0 hA (hEQ Q) hO (hvol Q) (not_lt.1 hQ.2.1)
  by_cases hq : q = ∞
  · subst hq
    simp only [toReal_top, _root_.inv_zero, rpow_zero, one_mul, mul_one, nrm_top]
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x => ?_)
    rw [sq, nrm_count_top]
    refine iSup_le fun Q => ?_
    by_cases hx : x ∈ near K Q
    swap; · simp [hx]
    by_cases hQ : Q ∈ C
    swap; · simp [hQ]
    simp only [hx, hQ, indicator_of_mem]
    have hne : (E Q \ O).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := volume) fun hz => ?_
      have h1 := hkey Q hQ
      rw [hz, mul_zero] at h1
      have h2 := hvol Q
      rw [le_antisymm h1 bot_le, mul_zero] at h2
      exact volume_carrier_ne_zero Q (le_antisymm h2 bot_le)
    obtain ⟨y, hy, hy'⟩ := hne
    exact (le_sq h0 E U hy).trans (not_lt.1 hy')
  · have hp := toReal_pos h0 hq
    set s := q.toReal with hs
    have hsq : ∀ (E' : Cube n → Set (Space n)) (U' : Cube n → ℝ≥0∞) (x : Space n),
        sq q E' U' x ^ s = ∑' Q, (E' Q).indicator (fun _ => U' Q ^ s) x := by
      intro E' U' x
      rw [sq, nrm_count hq, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', rpow_one]
      refine tsum_congr fun Q => ?_
      by_cases hx : x ∈ E' Q <;> simp [hx, hp, ← hs]
    have hmain : ∫⁻ x, sq q (near K) (C.indicator U) x ^ s
        ≤ (2 * A * ENNReal.ofReal ((2 * K) ^ n)) * ((2 : ℝ≥0∞) ^ (i.1 + 1)) ^ s
          * volume (carrier i.2) := by
      calc ∫⁻ x, sq q (near K) (C.indicator U) x ^ s
          = ∑' Q, (C.indicator U Q) ^ s * volume (near K Q) := by
            simp_rw [hsq]
            rw [lintegral_tsum fun Q =>
              (measurable_const.indicator (measurableSet_near K Q)).aemeasurable]
            exact tsum_congr fun Q => lintegral_indicator_const (measurableSet_near K Q) _
        _ ≤ ∑' Q, (2 * A * ENNReal.ofReal ((2 * K) ^ n)) *
              ((C.indicator U Q) ^ s * volume (E Q \ O)) := by
            refine ENNReal.tsum_le_tsum fun Q => ?_
            by_cases hQ : Q ∈ C
            · rw [volume_near hK]
              calc C.indicator U Q ^ s * (ENNReal.ofReal ((2 * K) ^ n) * volume (carrier Q))
                  ≤ C.indicator U Q ^ s * (ENNReal.ofReal ((2 * K) ^ n)
                    * (A * (2 * volume (E Q \ O)))) := by
                    gcongr
                    exact (hvol Q).trans (by gcongr; exact hkey Q hQ)
                _ = _ := by ring
            · simp [hQ, hp]
        _ = (2 * A * ENNReal.ofReal ((2 * K) ^ n)) *
              ∫⁻ x, ∑' Q, (E Q \ O).indicator (fun _ => (C.indicator U Q) ^ s) x := by
            rw [ENNReal.tsum_mul_left, lintegral_tsum fun Q =>
              (measurable_const.indicator ((hE Q).diff hO)).aemeasurable]
            congr 1
            exact tsum_congr fun Q => (lintegral_indicator_const ((hE Q).diff hO) _).symm
        _ ≤ (2 * A * ENNReal.ofReal ((2 * K) ^ n)) *
              ∫⁻ x, (carrier i.2).indicator (fun _ => ((2 : ℝ≥0∞) ^ (i.1 + 1)) ^ s) x := by
            gcongr with x
            by_cases hx : x ∈ carrier i.2 \ O
            · rw [indicator_of_mem hx.1]
              refine le_trans ?_ (ENNReal.rpow_le_rpow (not_lt.1 hx.2) hp.le)
              rw [hB, hsq]
              refine ENNReal.tsum_le_tsum fun Q => ?_
              by_cases h1 : x ∈ E Q
              · by_cases h2 : Q ∈ C <;> simp [h1, h2, hx.2, hp]
              · simp [h1]
            · refine le_trans (le_of_eq ?_) (zero_le)
              rw [ENNReal.tsum_eq_zero]
              intro Q
              by_cases h2 : Q ∈ C
              · refine indicator_of_notMem (s := E Q \ O) (fun h => hx ⟨h2.2.2.2.2 (hEQ Q h.1), h.2⟩) _
              · simp [h2, hp]
        _ = _ := by rw [lintegral_indicator_const (measurableSet_carrier _)]; ring
    rw [nrm_of_ne_top hq, ENNReal.rpow_inv_le_iff hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp.ne', rpow_one, rpow_one]
    exact hmain

theorem near_subset_near {K : ℝ} (hK : 0 ≤ K) {Q J : Cube n} (h1 : Q.1 ≤ J.1)
    (h2 : carrier Q ⊆ carrier J) : near K Q ⊆ near (K + 1) J := by
  intro x hx i
  obtain ⟨y, hy⟩ := carrier_nonempty Q
  have hs : side Q ≤ side J := zpow_le_zpow_right₀ one_le_two h1
  have hs0 := side_pos Q
  have hcorner : (WithLp.toLp 2 fun i => side Q * (Q.2 i : ℝ) : Space n) ∈ carrier Q := by
    intro i
    simp only
    constructor <;> nlinarith
  have h3 := h2 hcorner i
  simp only at h3
  have h4 := abs_le.1 (hx i)
  have h5 : K * side Q ≤ K * side J := mul_le_mul_of_nonneg_left hs hK
  rw [abs_le]
  constructor <;> nlinarith [h3.1, h3.2]

end Class

/-- **Change of aperture.** -/
theorem aperture_change [NeZero n] {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q)
    {K : ℝ} (hK : 0 ≤ K) {A : ℝ≥0∞} (hA0 : A ≠ 0) (hA : A ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (U : Cube n → ℝ≥0∞) (E : Cube n → Set (Space n)),
      (∀ Q, MeasurableSet (E Q)) → (∀ Q, E Q ⊆ carrier Q) →
      (∀ Q, volume (carrier Q) ≤ A * volume (E Q)) →
      ∫⁻ x, sq q (near K) U x ^ p ≤ C * ∫⁻ x, sq q E U x ^ p := by
  classical
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have h0 : q ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpq) bot_le)
  have hinv : q.toReal⁻¹ ≤ p⁻¹ := by
    by_cases hq : q = ∞
    · simp [hq, hp.le]
    · have : p ≤ q.toReal := by
        rw [← toReal_ofReal hp.le]; exact toReal_mono hq hpq
      exact inv_anti₀ hp this
  set c₁ := (2 * A * ENNReal.ofReal ((2 * K) ^ n)) ^ q.toReal⁻¹ with hc₁
  set c₂ := ENNReal.ofReal ((2 * (K + 1)) ^ n) with hc₂
  have hc₁t : c₁ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ofNat_ne_top hA) ofReal_ne_top)
  set c₃ := (c₁ * 2 * c₂ ^ (p⁻¹ - q.toReal⁻¹)) ^ p with hc₃
  have hc₃t : c₃ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hc₁t ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hinv) ofReal_ne_top))
  have hDt : 2 * A * layerC p ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ofNat_ne_top hA)
    (layerC_ne_top hp)
  refine ⟨(c₃ + 1) * (2 * A * layerC p), ENNReal.mul_ne_top (by finiteness) hDt,
    fun U E hE hEQ hvol => ?_⟩
  set B := sq q E U with hB
  have hBm : Measurable B := measurable_sq q hE U
  by_cases hfin : ∫⁻ x, B x ^ p = ∞
  · rw [hfin, ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero two_ne_zero hA0) (layerC_ne_zero p))
  set Fam := densityFam A B with hFam
  have hanti : Antitone Fam := densityFam_antitone A B
  have hdens : ∀ k, ∀ J ∈ Fam k,
      volume (carrier J) ≤ 2 * A * volume (carrier J ∩ {x | (2 : ℝ≥0∞) ^ k < B x}) :=
    fun k J hJ => le_of_lt hJ
  have hbdd : ∀ k, ∃ N : ℤ, ∀ Q ∈ Fam k, Q.1 ≤ N := fun k =>
    bdd_of_volume_le (c := 2 * A * volume {x | (2 : ℝ≥0∞) ^ k < B x})
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ofNat_ne_top hA)
        (level_volume_ne_top hBm hp hfin k))
      fun J hJ => (hdens k J hJ).trans (by gcongr; exact inter_subset_right)
  have hex : ∀ Q, U Q ≠ 0 → ∃ i, Q ∈ cls Fam i := by
    intro Q hQ
    refine exists_cls hanti hbdd ?_ ?_
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 : ℝ≥0∞) ^ k < U Q := by
        by_cases ht : U Q = ∞
        · exact ⟨0, by simp [ht]⟩
        · obtain ⟨k, hk, -⟩ := ENNReal.exists_mem_Ioc_zpow hQ ht one_lt_two ofNat_ne_top
          exact ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : E Q ⊆ carrier Q ∩ {x | (2 : ℝ≥0∞) ^ k < B x} := fun x hx =>
        ⟨hEQ Q hx, hk.trans_le (le_sq h0 E U hx)⟩
      have h2 : volume (carrier Q) ≤ A * volume (carrier Q ∩ {x | (2 : ℝ≥0∞) ^ k < B x}) :=
        (hvol Q).trans (by gcongr)
      change volume (carrier Q) < 2 * A * _
      rw [mul_assoc, two_mul]
      refine lt_of_lt_of_le ?_ (add_le_add h2 h2)
      exact ENNReal.lt_add_right (volume_carrier_ne_top Q) (volume_carrier_ne_zero Q)
    · have hv : volume (carrier Q) / (2 * A) ≠ 0 :=
        (ENNReal.div_pos (volume_carrier_ne_zero Q) (ENNReal.mul_ne_top ofNat_ne_top hA)).ne'
      obtain ⟨k, hk⟩ := exists_level_volume_lt hBm hp hfin hv
      refine ⟨k, fun hQ => ?_⟩
      have h1 : volume (carrier Q) < 2 * A * (volume (carrier Q) / (2 * A)) := by
        refine lt_of_lt_of_le (show volume (carrier Q)
          < 2 * A * volume (carrier Q ∩ {x | (2 : ℝ≥0∞) ^ k < B x}) from hQ) ?_
        gcongr
        exact (measure_mono inter_subset_right).trans hk.le
      rw [ENNReal.mul_div_cancel (mul_ne_zero two_ne_zero hA0)
        (ENNReal.mul_ne_top ofNat_ne_top hA)] at h1
      exact lt_irrefl _ h1
  set G : ℤ × Cube n → Space n → ℝ≥0∞ := fun i => sq q (near K) ((cls Fam i).indicator U) with hG
  have hGm : ∀ i, Measurable (G i) := fun i => measurable_sq q (measurableSet_near K) _
  have hpt : ∀ x, sq q (near K) U x ^ p ≤ ∑' i, G i x ^ p := by
    intro x
    refine nrm_rpow_le_tsum (μ := Measure.count) hp hpq
      (G := fun i Q => (near K Q).indicator (fun _ => (cls Fam i).indicator U Q) x)
      (fun i => (measurable_of_countable _).aemeasurable)
      (Filter.Eventually.of_forall fun Q => ?_)
    by_cases hU : U Q = 0
    · simp [hU, hp]
    · obtain ⟨i, hi⟩ := hex Q hU
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
      simp [hi]
  have hone : ∀ i, ∫⁻ x, G i x ^ p ≤ c₃ * (maxl (Fam i.1)).indicator
      (fun J => ((2 : ℝ≥0∞) ^ i.1) ^ p * volume (carrier J)) i.2 := by
    intro i
    by_cases hJ : i.2 ∈ maxl (Fam i.1)
    · rw [indicator_of_mem hJ]
      have hsupp : ∀ x, x ∉ near (K + 1) i.2 → G i x = 0 := by
        intro x hx
        refine (nrm_congr_ae (Filter.Eventually.of_forall fun Q => ?_)).trans (nrm_zero h0)
        by_cases hQ : Q ∈ cls Fam i
        · exact indicator_of_notMem
            (fun h => hx (near_subset_near hK hQ.2.2.2.1 hQ.2.2.2.2 h)) _
        · simp [hQ]
      have h1 := nrm_le_nrm_mul (μ := volume) hp' hpq (hGm i).aemeasurable
        (measurableSet_near (K + 1) i.2) hsupp
      rw [toReal_ofReal hp.le] at h1
      have h2 := nrm_cls_le h0 hK hA0 hA hE hEQ hvol (U := U) i
      have hV0 := volume_carrier_ne_zero i.2
      have hVt := volume_carrier_ne_top i.2
      have h3 : nrm (ENNReal.ofReal p) volume (G i)
          ≤ c₁ * 2 * c₂ ^ (p⁻¹ - q.toReal⁻¹) * 2 ^ i.1 * volume (carrier i.2) ^ p⁻¹ := by
        refine h1.trans ?_
        calc nrm q volume (G i) * volume (near (K + 1) i.2) ^ (p⁻¹ - q.toReal⁻¹)
            ≤ (c₁ * 2 ^ (i.1 + 1) * volume (carrier i.2) ^ q.toReal⁻¹)
              * (c₂ * volume (carrier i.2)) ^ (p⁻¹ - q.toReal⁻¹) := by
              rw [volume_near (by linarith)]
              gcongr
          _ = c₁ * 2 * c₂ ^ (p⁻¹ - q.toReal⁻¹) * 2 ^ i.1 *
              (volume (carrier i.2) ^ q.toReal⁻¹ * volume (carrier i.2) ^ (p⁻¹ - q.toReal⁻¹)) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hinv), two_zpow_succ]; ring
          _ = _ := by rw [← ENNReal.rpow_add _ _ hV0 hVt, add_sub_cancel]
      have h4 := nrm_rpow (μ := volume) hp' ofReal_ne_top (G i)
      rw [toReal_ofReal hp.le] at h4
      rw [← h4]
      refine (ENNReal.rpow_le_rpow h3 hp.le).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ← ENNReal.rpow_mul (volume _), inv_mul_cancel₀ hp.ne', rpow_one, mul_assoc]
    · have : ∀ x, G i x = 0 := fun x => by
        refine (nrm_congr_ae (Filter.Eventually.of_forall fun Q => ?_)).trans (nrm_zero h0)
        have hQ : Q ∉ cls Fam i := fun h => hJ h.2.2.1
        simp [hQ]
      simp [this, hp]
  calc ∫⁻ x, sq q (near K) U x ^ p ≤ ∫⁻ x, ∑' i, G i x ^ p := lintegral_mono hpt
    _ = ∑' i, ∫⁻ x, G i x ^ p := lintegral_tsum fun i => ((hGm i).pow_const _).aemeasurable
    _ ≤ ∑' i : ℤ × Cube n, c₃ * (maxl (Fam i.1)).indicator
        (fun J => ((2 : ℝ≥0∞) ^ i.1) ^ p * volume (carrier J)) i.2 := ENNReal.tsum_le_tsum hone
    _ ≤ c₃ * (2 * A * layerC p * ∫⁻ x, B x ^ p) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact sum_cls_le hBm hdens hp
    _ ≤ _ := by rw [← mul_assoc c₃]; gcongr; exact le_self_add

end WhitneyTentSpaces
