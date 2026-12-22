import WhitneyTentSpaces.Atoms

/-! # The atomic decomposition

The Whitney boxes are distributed over stopping classes without being cut. No condition relating `q`
and `r` is needed. -/

open MeasureTheory ENNReal Set Filter Topology

namespace WhitneyTentSpaces

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The lower corner of a dyadic cube. -/
noncomputable def corner (Q : Cube n) : Space n := WithLp.toLp 2 fun i => side Q * Q.2 i

/-- The Whitney boxes of the dyadic subcubes of `J` lie in the tent over a ball of comparable size. -/
theorem whitneyBox_subset_tent {m : ℝ} (hm : 0 < m) {Q J : Cube n} (h1 : Q.1 ≤ J.1)
    (h2 : carrier Q ⊆ carrier J) :
    whitneyBox m Q ⊆ tent m (corner J) ((n + 1) * side J) := by
  intro z hz
  have hs0 := side_pos J
  have hs : side Q ≤ side J := zpow_le_zpow_right₀ one_le_two h1
  have ht0 := pos_of_mem_whitneyBox hz
  refine ⟨ht0, fun y hy => ?_⟩
  have h3 : z.1 ^ m⁻¹ ≤ side J := by
    refine le_trans ?_ hs
    calc z.1 ^ m⁻¹ ≤ (side Q ^ m) ^ m⁻¹ := Real.rpow_le_rpow ht0.le hz.1.2 (by positivity)
      _ = side Q := by
        rw [← Real.rpow_mul (side_pos Q).le, mul_inv_cancel₀ hm.ne', Real.rpow_one]
  have h4 : dist z.2 (corner J) ≤ n * side J := by
    have hz2 := h2 hz.2
    have hc : ∀ i, dist (z.2 i) (corner J i) ^ 2 ≤ side J ^ 2 := by
      intro i
      have h5 := hz2 i
      rw [Real.dist_eq, sq_abs]
      simp only [corner]
      exact sq_le_sq' (by linarith [h5.1]) (by linarith [h5.2])
    rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i, dist (z.2 i) (corner J i) ^ 2 ≤ ∑ _i : Fin n, side J ^ 2 :=
          Finset.sum_le_sum fun i _ => hc i
      _ = n * side J ^ 2 := by simp
      _ ≤ (n * side J) ^ 2 := by
        rw [mul_pow]
        gcongr
        exact_mod_cast Nat.le_self_pow two_ne_zero n
  rw [Metric.mem_ball] at hy ⊢
  calc dist y (corner J) ≤ dist y z.2 + dist z.2 (corner J) := dist_triangle _ _ _
    _ < side J + n * side J := by linarith
    _ = _ := by ring

theorem coef_mono {m β : ℝ} {q r : ℝ≥0∞} {F G : ℝ × Space n → ℝ≥0∞} {Q : Cube n}
    (h : ∀ z ∈ whitneyBox m Q, F z ≤ G z) : coef m β q r F Q ≤ coef m β q r G Q := by
  unfold coef; gcongr; exact avg_mono (measurableSet_whitneyBox m Q) h

theorem coef_eq_zero {m β : ℝ} {q r : ℝ≥0∞} (hr : r ≠ 0) {F : ℝ × Space n → ℝ≥0∞} {Q : Cube n}
    (h : ∀ z ∈ whitneyBox m Q, F z = 0) : coef m β q r F Q = 0 := by
  unfold coef
  rw [avg_congr (measurableSet_whitneyBox m Q) h, avg, nrm_zero hr, mul_zero, mul_zero]

theorem ae_eq_zero_of_coef {m β : ℝ} {q r : ℝ≥0∞} (hr : r ≠ 0) {F : ℝ × Space n → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict (halfSpace n))) {Q : Cube n}
    (h : coef m β q r F Q = 0) : ∀ᵐ z ∂volume.restrict (whitneyBox m Q), F z = 0 := by
  have hh := height_pos m Q
  have hsub : whitneyBox m Q ⊆ halfSpace n := fun z hz => ⟨pos_of_mem_whitneyBox hz, mem_univ _⟩
  have h1 : ENNReal.ofReal (height m Q) ^ q.toReal⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (by simpa using hh) ofReal_ne_top).ne'
  have h2 : ENNReal.ofReal (height m Q ^ (-β)) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h3 : avg r volume (whitneyBox m Q) F = 0 := by simpa [coef, h1, h2] using h
  exact (avg_eq_zero_iff hr (volume_whitneyBox_ne_top m Q)
    (hF.mono_measure (Measure.restrict_mono_set _ hsub))).1 h3

/-- The cubes contained in the level set `{V > 2^k}`. -/
def levelFam (V : Space n → ℝ≥0∞) (k : ℤ) : Set (Cube n) :=
  {Q | carrier Q ⊆ {x | (2 : ℝ≥0∞) ^ k < V x}}

theorem levelFam_antitone (V : Space n → ℝ≥0∞) : Antitone (levelFam V) := fun _ _ hkl _ hQ _ hx =>
  lt_of_le_of_lt (ENNReal.zpow_le_of_le one_le_two hkl) (hQ hx)

/-- **The pointwise bound for a stopping class.** The cubes of a class near a given point are all near
the points of the smallest of them, and this cube is not contained in the next level set. -/
theorem sq_cls_le {q : ℝ≥0∞} (hq : q ≠ 0) {K : ℝ} (hK : 0 ≤ K) (U : Cube n → ℝ≥0∞)
    (i : ℤ × Cube n) (x : Space n) :
    sq q (near K) ((cls (levelFam (sq q (near (2 * K + 1)) U)) i).indicator U) x
      ≤ 2 ^ (i.1 + 1) := by
  classical
  set V := sq q (near (2 * K + 1)) U with hV
  refine nrm_count_le hq fun S _ => ?_
  set S' := S.filter fun Q => Q ∈ cls (levelFam V) i ∧ x ∈ near K Q with hS'
  rcases S'.eq_empty_or_nonempty with he | hne
  · refine le_trans (le_of_eq ?_) (zero_le)
    refine (nrm_congr_ae (Eventually.of_forall fun Q => ?_)).trans (nrm_zero hq)
    by_cases h1 : Q ∈ S
    · by_cases h2 : Q ∈ cls (levelFam V) i
      · by_cases h3 : x ∈ near K Q
        · have : Q ∈ S' := Finset.mem_filter.2 ⟨h1, h2, h3⟩
          simp [he] at this
        · simp [h1, h3]
      · simp [h1, h2]
    · simp [h1]
  · obtain ⟨Q₀, hQ₀, hmin⟩ := S'.exists_min_image (fun Q => Q.1) hne
    obtain ⟨-, hc₀, hx₀⟩ := Finset.mem_filter.1 hQ₀
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 hc₀.2.1
    refine le_trans ?_ (not_lt.1 hy')
    refine nrm_mono fun Q => ?_
    by_cases h1 : Q ∈ S
    swap; · simp [h1]
    by_cases h2 : Q ∈ cls (levelFam V) i
    swap; · simp [h1, h2]
    by_cases h3 : x ∈ near K Q
    swap; · simp [h1, h3]
    have hle : side Q₀ ≤ side Q :=
      zpow_le_zpow_right₀ one_le_two (hmin Q (Finset.mem_filter.2 ⟨h1, h2, h3⟩))
    have h4 : y ∈ near (2 * K + 1) Q := by
      intro j
      have h5 := abs_le.1 (hx₀ j)
      have h6 := abs_le.1 (h3 j)
      have h7 := hy j
      have h8 : K * side Q₀ ≤ K * side Q := mul_le_mul_of_nonneg_left hle hK
      have h9 := side_pos Q₀
      rw [abs_le]
      constructor <;> nlinarith [h7.1, h7.2]
    simp [h1, h2, h3, h4]

/-- For `q < ∞` the quasi-norm of `T^{q,q,r}_β` is equivalent to a weighted `ℓ^q`-norm. -/
theorem nrm_sq_rpow {q : ℝ≥0∞} (hq : q ≠ 0) (hqt : q ≠ ∞) (U : Cube n → ℝ≥0∞) :
    nrm q volume (sq q carrier U) ^ q.toReal = ∑' Q, U Q ^ q.toReal * volume (carrier Q) := by
  have hp := toReal_pos hq hqt
  rw [nrm_rpow hq hqt]
  have : ∀ x, sq q carrier U x ^ q.toReal
      = ∑' Q, (carrier Q).indicator (fun _ => U Q ^ q.toReal) x := by
    intro x
    rw [sq, nrm_rpow hq hqt, lintegral_count]
    refine tsum_congr fun Q => ?_
    by_cases hx : x ∈ carrier Q <;> simp [hx, hp]
  simp_rw [this]
  rw [lintegral_tsum fun Q => (measurable_const.indicator (measurableSet_carrier Q)).aemeasurable]
  exact tsum_congr fun Q => lintegral_indicator_const (measurableSet_carrier Q) _

/-- The part of the half-space which belongs to a stopping class. -/
noncomputable def region (m : ℝ) (C : Set (Cube n)) : Set (ℝ × Space n) := ⋃ Q ∈ C, whitneyBox m Q

theorem measurableSet_region (m : ℝ) (C : Set (Cube n)) : MeasurableSet (region m C) :=
  MeasurableSet.biUnion (to_countable C) fun Q _ => measurableSet_whitneyBox m Q

theorem mem_region_iff {m : ℝ} (hm : 0 < m) {C : Set (Cube n)} {Q : Cube n} {z : ℝ × Space n}
    (hz : z ∈ whitneyBox m Q) : z ∈ region m C ↔ Q ∈ C := by
  constructor
  · intro h
    obtain ⟨R, hR, hz'⟩ := mem_iUnion₂.1 h
    rwa [whitneyBox_unique hm hz hz']
  · exact fun h => mem_iUnion₂.2 ⟨Q, h, hz⟩

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- **Atomic decomposition**, for `0 < p < ∞`, `p ≤ q ≤ ∞` and `0 < r ≤ ∞`. The atoms satisfy the
strongest size condition, `s = ∞`, and at every point at most one term of the series is different from
zero. If moreover `q < ∞` and the function belongs to `T^{q,q,r}_β`, the
series converges to it also in that space. -/
theorem atomic_decomposition [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    {q r : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × Space n → E, MemTent m β (ENNReal.ofReal p) q r f →
      ∃ (l : ℤ × Cube n → 𝕜) (a : ℤ × Cube n → ℝ × Space n → E),
        (∀ i, IsAtom m β p q r ∞ (a i)) ∧
        (∀ᵐ z ∂volume.restrict (halfSpace n), HasSum (fun i => l i • a i z) (f z)) ∧
        (∀ i j z, l i • a i z ≠ 0 → l j • a j z ≠ 0 → i = j) ∧
        (∑' i, ‖l i‖ₑ ^ p) ^ p⁻¹ ≤ C * tentNormOf m β (ENNReal.ofReal p) q r f ∧
        (q ≠ ∞ → tentNormOf m β q q r f ≠ ∞ →
          Tendsto (fun S : Finset (ℤ × Cube n) => tentNormOf m β q q r
            fun z => f z - ∑ i ∈ S, l i • a i z) atTop (𝓝 0)) := by
  classical
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hq : q ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpq) bot_le)
  obtain ⟨C₁, hC₁, h1⟩ := exists_dyadic_le_tentNorm (n := n) hm β hp hpq hr
    (K := 2 * 5 + 1) (by norm_num)
  obtain ⟨C₂', hC₂', h2'⟩ := exists_lusin_le (n := n) hm β hq hr
  -- a positive real constant for the upper comparison
  set C₂ : ℝ := C₂'.toReal + 1 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  have h2 : ∀ (F : ℝ × Space n → ℝ≥0∞) (x : Space n),
      lusin m β q r F x ≤ ENNReal.ofReal C₂ * sq q (near 5) (coef m β q r F) x := fun F x => by
    refine (h2' F x).trans ?_
    gcongr
    exact ENNReal.le_ofReal_iff_toReal_le hC₂' hC₂0.le |>.2 (by simp [hC₂])
  set v : ℝ≥0∞ := volume (Metric.ball (0 : Space n) 1) with hv
  have hv0 : v ≠ 0 := volume_unit_ball_ne_zero
  have hvt : v ≠ ∞ := volume_unit_ball_ne_top
  set γ : ℝ≥0∞ := ENNReal.ofReal (((n : ℝ) + 1) ^ n) * v with hγ
  have hγt : γ ≠ ∞ := ENNReal.mul_ne_top ofReal_ne_top hvt
  have hball : ∀ J : Cube n, volume (Metric.ball (corner J) ((n + 1) * side J))
      = γ * volume (carrier J) := by
    intro J
    have := side_pos J
    rw [volume_ball_eq _ (by positivity), volume_carrier, mul_pow,
      ENNReal.ofReal_mul (by positivity), hγ]
    ring
  set c₃ : ℝ≥0∞ := (ENNReal.ofReal C₂ * 2 * γ ^ p⁻¹) ^ p with hc₃
  have hc₃t : c₃ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ofReal_ne_top ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hγt))
  refine ⟨(c₃ * layerC p) ^ p⁻¹ * C₁, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) (ENNReal.mul_ne_top hc₃t (layerC_ne_top hp))) hC₁, fun f hf => ?_⟩
  set F : ℝ × Space n → ℝ≥0∞ := fun z => ‖f z‖ₑ with hF
  have hFm : AEMeasurable F (volume.restrict (halfSpace n)) := hf.1.enorm
  set U := coef m β q r F with hU
  set V := sq q (near (2 * 5 + 1)) U with hV
  have hVm : Measurable V := measurable_sq q (measurableSet_near _) U
  have hVn : nrm (ENNReal.ofReal p) volume V ≤ C₁ * tentNormOf m β (ENNReal.ofReal p) q r f := h1 F
  have hVp : ∫⁻ x, V x ^ p = nrm (ENNReal.ofReal p) volume V ^ p := by
    have := nrm_rpow (μ := volume) hp' ofReal_ne_top V
    rw [toReal_ofReal hp.le] at this
    exact this.symm
  have hVfin : ∫⁻ x, V x ^ p ≠ ∞ := by
    rw [hVp]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC₁ hf.2) hVn)
  set Fam := levelFam V with hFam
  have hanti : Antitone Fam := levelFam_antitone V
  have hdens : ∀ k, ∀ J ∈ Fam k,
      volume (carrier J) ≤ 1 * volume (carrier J ∩ {x | (2 : ℝ≥0∞) ^ k < V x}) := by
    intro k J hJ
    rw [one_mul, inter_eq_left.2 hJ]
  have hbdd : ∀ k, ∃ N : ℤ, ∀ Q ∈ Fam k, Q.1 ≤ N := fun k =>
    bdd_of_volume_le (level_volume_ne_top hVm hp hVfin k) fun J hJ => measure_mono hJ
  have hex : ∀ Q, U Q ≠ 0 → ∃ i, Q ∈ cls Fam i := by
    intro Q hQ
    refine exists_cls hanti hbdd ?_ ?_
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 : ℝ≥0∞) ^ k < U Q := by
        by_cases ht : U Q = ∞
        · exact ⟨0, by simp [ht]⟩
        · obtain ⟨k, hk, -⟩ := ENNReal.exists_mem_Ioc_zpow hQ ht one_lt_two ofNat_ne_top
          exact ⟨k, hk⟩
      exact ⟨k, fun x hx => hk.trans_le (le_sq hq (near (2 * 5 + 1)) U
        (near_mono (by norm_num) Q (carrier_subset_near Q hx)))⟩
    · obtain ⟨k, hk⟩ := exists_level_volume_lt hVm hp hVfin (volume_carrier_ne_zero Q)
      exact ⟨k, fun h => absurd (measure_mono h) (not_le.2 hk)⟩
  -- coefficients
  set lr : ℤ × Cube n → ℝ := fun i => if i.2 ∈ maxl (Fam i.1) then
    (ENNReal.ofReal C₂ * 2 ^ (i.1 + 1) * (γ * volume (carrier i.2)) ^ p⁻¹).toReal else 0 with hlr
  have hγ0 : γ ≠ 0 := mul_ne_zero
    (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) hv0
  have hB0 : ∀ J : Cube n, γ * volume (carrier J) ≠ 0 := fun J =>
    mul_ne_zero hγ0 (volume_carrier_ne_zero J)
  have hBt : ∀ J : Cube n, γ * volume (carrier J) ≠ ∞ := fun J =>
    ENNReal.mul_ne_top hγt (volume_carrier_ne_top J)
  have hval0 : ∀ i : ℤ × Cube n,
      ENNReal.ofReal C₂ * 2 ^ (i.1 + 1) * (γ * volume (carrier i.2)) ^ p⁻¹ ≠ 0 := fun i =>
    mul_ne_zero (mul_ne_zero (by simpa using hC₂0) (two_zpow_ne_zero _))
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hB0 _)) (hBt _)).ne'
  have hvalt : ∀ i : ℤ × Cube n,
      ENNReal.ofReal C₂ * 2 ^ (i.1 + 1) * (γ * volume (carrier i.2)) ^ p⁻¹ ≠ ∞ := fun i =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ofReal_ne_top (two_zpow_ne_top _))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hBt _))
  have hlr0 : ∀ i, 0 ≤ lr i := fun i => by simp only [hlr]; split_ifs <;> positivity
  have hlpos : ∀ i, i.2 ∈ maxl (Fam i.1) → 0 < lr i := fun i hi => by
    simp only [hlr, if_pos hi]; exact toReal_pos (hval0 i) (hvalt i)
  have hle : ∀ i, i.2 ∈ maxl (Fam i.1) → ENNReal.ofReal (lr i)
      = ENNReal.ofReal C₂ * 2 ^ (i.1 + 1) * (γ * volume (carrier i.2)) ^ p⁻¹ := fun i hi => by
    simp only [hlr, if_pos hi]; exact ofReal_toReal (hvalt i)
  have hln : ∀ i, ‖((lr i : ℝ) : 𝕜)‖ₑ = ENNReal.ofReal (lr i) := fun i => by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (hlr0 i)]
  set P : ℤ × Cube n → Set (ℝ × Space n) := fun i => region m (cls Fam i) with hP
  have hterm : ∀ i z, ((lr i : ℝ) : 𝕜) • (((lr i : ℝ) : 𝕜)⁻¹ • (P i).indicator f z)
      = (P i).indicator f z := by
    intro i z
    by_cases hi : i.2 ∈ maxl (Fam i.1)
    · rw [smul_inv_smul₀]
      exact_mod_cast (hlpos i hi).ne'
    · have : z ∉ P i := by
        intro hz
        obtain ⟨R, hR, -⟩ := mem_iUnion₂.1 hz
        exact hi hR.2.2.1
      simp [this]
  have hPm : ∀ i, MeasurableSet (P i) := fun i => measurableSet_region m _
  -- almost every point where `f` does not vanish belongs to exactly one class
  have hcov : ∀ᵐ z ∂volume.restrict (halfSpace n), (∀ i, z ∉ P i) → f z = 0 := by
    have h3 : ∀ Q : Cube n, ∀ᵐ z ∂volume.restrict (halfSpace n),
        z ∈ whitneyBox m Q → U Q = 0 → f z = 0 := by
      intro Q
      by_cases hQ : U Q = 0
      · have h4 := ae_eq_zero_of_coef hr hFm hQ
        rw [ae_restrict_iff' (measurableSet_whitneyBox m Q)] at h4
        refine ae_restrict_of_ae (h4.mono fun z hz hz' _ => ?_)
        simpa [hF] using hz hz'
      · exact Eventually.of_forall fun z _ h => absurd h hQ
    filter_upwards [ae_all_iff.2 h3, ae_restrict_mem measurableSet_halfSpace] with z hz hz0 hno
    obtain ⟨Q, hQ⟩ := exists_mem_whitneyBox hm hz0.1
    refine hz Q hQ ?_
    by_contra hU0
    obtain ⟨i, hi⟩ := hex Q hU0
    exact hno i ((mem_region_iff hm hQ).2 hi)
  have hPu : ∀ {i j z}, z ∈ P i → z ∈ P j → i = j := by
    intro i j z hi hj
    obtain ⟨Q, hQ, hz⟩ := mem_iUnion₂.1 hi
    exact cls_unique hanti hQ ((mem_region_iff hm hz).1 hj)
  refine ⟨fun i => ((lr i : ℝ) : 𝕜), fun i z => ((lr i : ℝ) : 𝕜)⁻¹ • (P i).indicator f z,
    fun i => ?_, ?_, ?_, ?_, ?_⟩
  · -- atoms
    by_cases hi : i.2 ∈ maxl (Fam i.1)
    swap
    · have : (fun z => ((lr i : ℝ) : 𝕜)⁻¹ • (P i).indicator f z) = fun _ => 0 := by
        funext z
        have : lr i = 0 := by simp only [hlr, if_neg hi]
        simp [this]
      change IsAtom m β p q r ∞ fun z => ((lr i : ℝ) : 𝕜)⁻¹ • (P i).indicator f z
      rw [this]
      exact isAtom_zero m β p hq hr top_ne_zero
    have hs := side_pos i.2
    refine ⟨(hf.1.indicator (hPm i)).const_smul _, corner i.2, (n + 1) * side i.2, by positivity,
      Eventually.of_forall fun z hz => ?_, ?_⟩
    · have : z ∉ P i := by
        intro hz'
        obtain ⟨R, hR, hzR⟩ := mem_iUnion₂.1 hz'
        exact hz (whitneyBox_subset_tent hm hR.2.2.2.1 hR.2.2.2.2 hzR)
      simp [this]
    · have hinv : ‖((lr i : ℝ) : 𝕜)⁻¹‖ₑ = (ENNReal.ofReal (lr i))⁻¹ := by
        rw [enorm_inv (by exact_mod_cast (hlpos i hi).ne'), hln]
      have hlinv : (ENNReal.ofReal (lr i))⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.2 (by simpa using hlpos i hi)
      rw [nrm_top, hball]
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
      have h3 : lusin m β q r (fun z => ‖((lr i : ℝ) : 𝕜)⁻¹ • (P i).indicator f z‖ₑ) x
          = (ENNReal.ofReal (lr i))⁻¹ * lusin m β q r (fun z => ‖(P i).indicator f z‖ₑ) x := by
        simp_rw [enorm_smul, hinv]
        exact lusin_const_mul hq hr hlinv _ x
      have h4 : sq q (near 5) (coef m β q r fun z => ‖(P i).indicator f z‖ₑ) x
          ≤ 2 ^ (i.1 + 1) := by
        refine le_trans ?_ (sq_cls_le hq (by norm_num : (0 : ℝ) ≤ 5) U i x)
        refine sq_mono fun Q hx hne => ⟨hx, ?_⟩
        by_cases hQ : Q ∈ cls Fam i
        · rw [indicator_of_mem hQ]
          refine coef_mono fun z _ => ?_
          by_cases hz : z ∈ P i <;> simp [hz, hF]
        · refine absurd (coef_eq_zero hr fun z hz => ?_) hne
          have : z ∉ P i := fun h => hQ ((mem_region_iff hm hz).1 h)
          simp [this]
      rw [h3]
      calc (ENNReal.ofReal (lr i))⁻¹ * lusin m β q r (fun z => ‖(P i).indicator f z‖ₑ) x
          ≤ (ENNReal.ofReal (lr i))⁻¹ * (ENNReal.ofReal C₂ * 2 ^ (i.1 + 1)) := by
            gcongr; exact (h2 _ x).trans (by gcongr)
        _ = (γ * volume (carrier i.2)) ^ (-p⁻¹) := by
            have hX0 : ENNReal.ofReal C₂ * 2 ^ (i.1 + 1) ≠ 0 :=
              mul_ne_zero (by simpa using hC₂0) (two_zpow_ne_zero _)
            have hXt : ENNReal.ofReal C₂ * 2 ^ (i.1 + 1) ≠ ∞ :=
              ENNReal.mul_ne_top ofReal_ne_top (two_zpow_ne_top _)
            rw [hle i hi, ENNReal.mul_inv (Or.inl hX0) (Or.inl hXt), ENNReal.rpow_neg,
              mul_right_comm, ENNReal.inv_mul_cancel hX0 hXt, one_mul]
        _ = _ := by simp
  · -- summation
    filter_upwards [hcov] with z hz
    simp_rw [hterm]
    by_cases h3 : ∃ i, z ∈ P i
    · obtain ⟨i, hi⟩ := h3
      have := hasSum_single (f := fun j => (P j).indicator f z) i fun j hj =>
        indicator_of_notMem (fun h => hj (hPu h hi)) _
      simpa [hi] using this
    · push_neg at h3
      rw [hz h3]
      simp only [h3, not_false_eq_true, indicator_of_notMem]
      exact hasSum_zero
  · -- disjoint supports
    intro i j z hi hj
    have h3 : ∀ i, z ∉ P i → ((lr i : ℝ) : 𝕜) • ((lr i : ℝ) : 𝕜)⁻¹ • (P i).indicator f z = 0 :=
      fun i h => by rw [indicator_of_notMem h, smul_zero, smul_zero]
    exact hPu (not_not.1 fun h => hi (h3 i h)) (not_not.1 fun h => hj (h3 j h))
  · -- coefficients
    have h3 : ∑' i, ‖((lr i : ℝ) : 𝕜)‖ₑ ^ p ≤ c₃ * (layerC p * ∫⁻ x, V x ^ p) := by
      calc ∑' i, ‖((lr i : ℝ) : 𝕜)‖ₑ ^ p
          = ∑' i : ℤ × Cube n, c₃ * (maxl (Fam i.1)).indicator
              (fun J => ((2 : ℝ≥0∞) ^ i.1) ^ p * volume (carrier J)) i.2 := by
            refine tsum_congr fun i => ?_
            rw [hln]
            by_cases hi : i.2 ∈ maxl (Fam i.1)
            · rw [hle i hi, indicator_of_mem hi, hc₃, two_zpow_succ,
                ENNReal.mul_rpow_of_nonneg γ _ (by positivity)]
              calc _ = (ENNReal.ofReal C₂ * 2 * γ ^ p⁻¹ * (2 ^ i.1 * volume (carrier i.2) ^ p⁻¹)) ^ p := by
                    congr 1; ring
                _ = _ := by
                    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
                      ENNReal.mul_rpow_of_nonneg (2 ^ i.1) _ hp.le, ← ENNReal.rpow_mul (volume _),
                      inv_mul_cancel₀ hp.ne', rpow_one]
            · simp [hlr, hi, hp]
        _ ≤ c₃ * (1 * layerC p * ∫⁻ x, V x ^ p) := by
            rw [ENNReal.tsum_mul_left]; gcongr; exact sum_cls_le hVm hdens hp
        _ = _ := by rw [one_mul]
    calc (∑' i, ‖((lr i : ℝ) : 𝕜)‖ₑ ^ p) ^ p⁻¹
        ≤ (c₃ * layerC p * nrm (ENNReal.ofReal p) volume V ^ p) ^ p⁻¹ := by
          rw [← hVp, mul_assoc]; gcongr
      _ = (c₃ * layerC p) ^ p⁻¹ * nrm (ENNReal.ofReal p) volume V := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hp.ne', rpow_one]
      _ ≤ _ := by rw [mul_assoc]; gcongr
  · -- convergence in the space with p = q
    intro hqt hfq
    have hqr := toReal_pos hq hqt
    have hqq : ENNReal.ofReal q.toReal = q := ofReal_toReal hqt
    obtain ⟨C₄, hC₄, h4⟩ := tentNorm_equiv_dyadic (n := n) hm β hqr (q := q) (r := r) hqq.le hr
    rw [hqq] at h4
    set b : ℤ × Cube n → ℝ≥0∞ := fun i =>
      ∑' Q, (cls Fam i).indicator (fun Q => U Q ^ q.toReal * volume (carrier Q)) Q with hb
    have hbfin : ∑' i, b i ≠ ∞ := by
      have h5 : ∑' i, b i ≤ ∑' Q, U Q ^ q.toReal * volume (carrier Q) := by
        rw [hb, ENNReal.tsum_comm]
        refine ENNReal.tsum_le_tsum fun Q => ?_
        by_cases h6 : ∃ i, Q ∈ cls Fam i
        · obtain ⟨i, hi⟩ := h6
          rw [tsum_eq_single i fun j hj => indicator_of_notMem
            (fun h => hj (cls_unique hanti h hi)) _]
          exact indicator_le_self' (fun _ _ => zero_le) _
        · push_neg at h6
          simp [h6]
      refine ne_top_of_le_ne_top ?_ h5
      rw [← nrm_sq_rpow hq hqt]
      exact ENNReal.rpow_ne_top_of_nonneg hqr.le
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC₄ hfq) (h4 F).1)
    have hbd : ∀ S : Finset (ℤ × Cube n), tentNormOf m β q q r
        (fun z => f z - ∑ i ∈ S, ((lr i : ℝ) : 𝕜) • (((lr i : ℝ) : 𝕜)⁻¹ • (P i).indicator f z))
        ≤ C₄ * (∑' i : {i // i ∉ S}, b i) ^ q.toReal⁻¹ := by
      intro S
      simp_rw [hterm]
      refine (h4 _).2.trans ?_
      gcongr
      rw [ENNReal.le_rpow_inv_iff hqr, nrm_sq_rpow hq hqt, hb, ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun Q => ?_
      set c := coef m β q r (fun z => ‖f z - ∑ i ∈ S, (P i).indicator f z‖ₑ) Q with hc
      have hval : ∀ z ∈ whitneyBox m Q, ∀ i, Q ∈ cls Fam i → ∑ j ∈ S, (P j).indicator f z
          = if i ∈ S then f z else 0 := by
        intro z hz i hi
        have hzi : z ∈ P i := (mem_region_iff hm hz).2 hi
        have hother : ∀ j, j ≠ i → (P j).indicator f z = 0 := fun j hj =>
          indicator_of_notMem (fun h => hj (hPu h hzi)) _
        split_ifs with hiS
        · rw [Finset.sum_eq_single_of_mem i hiS fun j _ hj => hother j hj, indicator_of_mem hzi]
        · exact Finset.sum_eq_zero fun j hj => hother j fun h => hiS (h ▸ hj)
      by_cases h6 : ∃ i, Q ∈ cls Fam i
      · obtain ⟨i, hi⟩ := h6
        by_cases hiS : i ∈ S
        · have : c = 0 := coef_eq_zero hr fun z hz => by simp [hval z hz i hi, hiS]
          simp [this, hqr]
        · have hcU : c = U Q := le_antisymm
            (coef_mono fun z hz => by simp [hval z hz i hi, hiS, hF])
            (coef_mono fun z hz => by simp [hval z hz i hi, hiS, hF])
          refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (⟨i, hiS⟩ : {i // i ∉ S}))
          rw [indicator_of_mem hi, hcU]
      · push_neg at h6
        have hU0 : U Q = 0 := by
          by_contra h
          obtain ⟨i, hi⟩ := hex Q h
          exact h6 i hi
        have hcU : c ≤ U Q := coef_mono fun z hz => by
          have : ∀ j, z ∉ P j := fun j h => h6 j ((mem_region_iff hm hz).1 h)
          simp [this, hF]
        have : c = 0 := le_antisymm (hcU.trans hU0.le) bot_le
        simp [this, hqr]
    have h7 := ENNReal.tendsto_tsum_compl_atTop_zero hbfin
    have h8 : Tendsto (fun S : Finset (ℤ × Cube n) =>
        C₄ * (∑' i : {i // i ∉ S}, b i) ^ q.toReal⁻¹) atTop (𝓝 0) := by
      have h9 := (ENNReal.continuous_rpow_const (y := q.toReal⁻¹)).tendsto 0 |>.comp h7
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at h9
      simpa using ENNReal.Tendsto.const_mul h9 (Or.inr hC₄)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h8 (fun _ => zero_le) hbd

end WhitneyTentSpaces
