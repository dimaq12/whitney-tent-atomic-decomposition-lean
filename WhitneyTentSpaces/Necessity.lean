import WhitneyTentSpaces.Characterisation

/-! # Necessity of the conditions `p ≤ 1`, `p ≤ q`, `p ≤ r` in the synthesis theorem -/

open MeasureTheory ENNReal Set Filter Topology

namespace WhitneyTentSpaces

variable {n : ℕ}

/-- The unit cube `[0,1)^n`. -/
def unitCube (n : ℕ) : Cube n := (0, fun _ => 0)

theorem side_unitCube : side (unitCube n) = 1 := by simp [side, unitCube]

theorem volume_unitCube : volume (carrier (unitCube n)) = 1 := by
  rw [volume_carrier, side_unitCube]; simp

/-- The layer of height `(2^{(j-1)m}, 2^{jm}]` over the unit cube. -/
noncomputable def slab (n : ℕ) (m : ℝ) (j : ℤ) : Set (ℝ × Space n) :=
  Ioc (2 ^ (((j : ℝ) - 1) * m)) (2 ^ ((j : ℝ) * m)) ×ˢ carrier (unitCube n)

theorem measurableSet_slab (m : ℝ) (j : ℤ) : MeasurableSet (slab n m j) :=
  measurableSet_Ioc.prod (measurableSet_carrier _)

theorem mem_slab_iff {m : ℝ} (hm : 0 < m) {j : ℤ} (hj : j ≤ 0) {Q : Cube n} {z : ℝ × Space n}
    (hz : z ∈ whitneyBox m Q) : z ∈ slab n m j ↔ Q.1 = j ∧ carrier Q ⊆ carrier (unitCube n) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  rw [lower_eq] at h1
  rw [side_rpow] at h2
  constructor
  · rintro ⟨⟨h4, h5⟩, h6⟩
    have h7 : Q.1 = j := le_antisymm (generation_unique hm h1 h5) (generation_unique hm h4 h2)
    exact ⟨h7, carrier_subset (by rw [h7]; exact hj) h3 h6⟩
  · rintro ⟨rfl, h4⟩
    exact ⟨⟨h1, h2⟩, h4 h3⟩

/-- The value of a dyadic coefficient for a function which is constant on the Whitney box. -/
theorem coef_of_const {m : ℝ} (hm : 0 < m) {β : ℝ} {q r : ℝ≥0∞} (hr : r ≠ 0)
    {F : ℝ × Space n → ℝ≥0∞} {Q : Cube n}
    (h : ∀ z ∈ whitneyBox m Q, F z = ENNReal.ofReal (height m Q ^ (β - q.toReal⁻¹))) :
    coef m β q r F Q = 1 := by
  have hh := height_pos m Q
  rw [coef, avg_congr (measurableSet_whitneyBox m Q) h, avg_const hr (measurableSet_whitneyBox m Q)
    (volume_whitneyBox_ne_zero hm Q) (volume_whitneyBox_ne_top m Q),
    ENNReal.ofReal_rpow_of_nonneg hh.le (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hh, ← Real.rpow_add hh,
    show q.toReal⁻¹ + (-β + (β - q.toReal⁻¹)) = 0 by ring]
  simp

/-- If the coefficients of `F` are bounded by one and live on a single generation, the vertical functional
of `F` is bounded. -/
theorem exists_lusin_le_of_layer [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {q r : ℝ≥0∞} (hq : q ≠ 0)
    (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (F : ℝ × Space n → ℝ≥0∞) (j : ℤ), (∀ Q, coef m β q r F Q ≤ 1) →
      (∀ Q, Q.1 ≠ j → coef m β q r F Q = 0) → ∀ x, lusin m β q r F x ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_weighted_le (n := n) hm β hr
  refine ⟨C * ENNReal.ofReal (2 ^ m) ^ q.toReal⁻¹, ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ofReal_ne_top), fun F j h1 h2 x => ?_⟩
  set τ : ℝ := 2 ^ ((j : ℝ) * m) with hτ
  have hτ0 : 0 < τ := by positivity
  set X := ENNReal.ofReal τ ^ q.toReal⁻¹ with hX
  have hX0 : X ≠ 0 := (ENNReal.rpow_pos (by simpa using hτ0) ofReal_ne_top).ne'
  have hXt : X ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ofReal_ne_top
  set S : Set ℝ := Ioc 0 (2 ^ m * τ) with hS
  have hpt : ∀ t ∈ Ioi (0 : ℝ), weighted m β r F t x ≤ S.indicator (fun _ => C * X⁻¹) t := by
    intro t ht
    obtain ⟨k, hk1, hk2⟩ := exists_generation hm ht
    obtain ⟨Q, hQk, -, hle⟩ := h F x k t hk1 hk2
    by_cases hQ : Q.1 = j
    · have htS : t ∈ S := by
        refine ⟨ht, hk2.trans ?_⟩
        rw [hτ, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : (k : ℝ) ≤ j + 1 := by exact_mod_cast (by omega : k ≤ j + 1)
        nlinarith
      rw [indicator_of_mem htS]
      refine hle.trans ?_
      gcongr
      have h3 := h1 Q
      have h4 : height m Q = τ := by rw [height, side_rpow, hQ]
      rw [coef, h4, ← hX] at h3
      rw [h4]
      rwa [← one_div, ENNReal.le_div_iff_mul_le (Or.inl hX0) (Or.inl hXt), mul_comm]
    · refine hle.trans ((le_of_eq ?_).trans (zero_le))
      have h3 := h2 Q hQ
      have hh := height_pos m Q
      have h5 : ENNReal.ofReal (height m Q) ^ q.toReal⁻¹ ≠ 0 :=
        (ENNReal.rpow_pos (by simpa using hh) ofReal_ne_top).ne'
      rw [coef, mul_eq_zero, or_iff_right h5] at h3
      rw [h3, mul_zero]
  calc lusin m β q r F x
      ≤ nrm q (volume.restrict (Ioi 0)) (S.indicator fun _ => C * X⁻¹) :=
        nrm_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt))
    _ ≤ C * X⁻¹ * (volume.restrict (Ioi 0)) S ^ q.toReal⁻¹ :=
        nrm_le_of_le hq measurableSet_Ioc (fun t ht => (indicator_of_mem (s := S) ht _).le)
          (fun t ht => indicator_of_notMem (s := S) ht _)
    _ ≤ C * X⁻¹ * (ENNReal.ofReal (2 ^ m) * ENNReal.ofReal τ) ^ q.toReal⁻¹ := by
        gcongr
        refine (Measure.restrict_apply_le _ _).trans ?_
        rw [hS, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by positivity)]
    _ = C * ENNReal.ofReal (2 ^ m) ^ q.toReal⁻¹ * (X⁻¹ * X) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hX0 hXt, mul_one]

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Functions in a single layer over the unit cube with coefficients at most one are, up to a fixed
factor, atoms. -/
theorem exists_layer_atom [NeZero n] {m : ℝ} (hm : 0 < m) (β p : ℝ) {q r s : ℝ≥0∞}
    (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (g : ℝ × Space n → ℝ) (j : ℤ), j ≤ 0 → Measurable g → (∀ z, 0 ≤ g z) →
      (∀ z, z ∉ slab n m j → g z = 0) →
      (∀ Q, coef m β q r (fun z => ENNReal.ofReal (g z)) Q ≤ 1) →
      IsAtom m β p q r s fun z => ((κ * g z : ℝ) : 𝕜) := by
  obtain ⟨C', hC', h'⟩ := exists_lusin_le_of_layer (n := n) hm β hq hr
  set C : ℝ := C'.toReal + 1 with hC
  have hC0 : 0 < C := by positivity
  have hCC : C' ≤ ENNReal.ofReal C :=
    ENNReal.le_ofReal_iff_toReal_le hC' hC0.le |>.2 (by simp [hC])
  set W := volume (Metric.ball (corner (unitCube n)) ((n + 1) * side (unitCube n))) with hW
  have hρ : 0 < ((n : ℝ) + 1) * side (unitCube n) := by rw [side_unitCube]; positivity
  have hW0 : W ≠ 0 := (Metric.measure_ball_pos _ _ hρ).ne'
  have hWt : W ≠ ∞ := measure_ball_lt_top.ne
  have hWp0 : W ^ (-p⁻¹) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hW0, hWt]
  have hWpt : W ^ (-p⁻¹) ≠ ∞ := by simp [ENNReal.rpow_eq_top_iff, hW0, hWt]
  set κ₁ : ℝ := (W ^ (-p⁻¹)).toReal / C with hκ₁
  have hκ₁0 : 0 < κ₁ := div_pos (toReal_pos hWp0 hWpt) hC0
  set κ₂ : ℝ := (((3 : ℝ) ^ n) ^ s.toReal⁻¹)⁻¹ with hκ₂
  have hκ₂0 : 0 < κ₂ := by positivity
  refine ⟨κ₂ * κ₁, by positivity, fun g j hj hg hg0 hsupp hcoef => ?_⟩
  have hen : ∀ z, ‖((κ₁ * g z : ℝ) : 𝕜)‖ₑ = ENNReal.ofReal κ₁ * ENNReal.ofReal (g z) := fun z => by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hκ₁0.le (hg0 z)),
      ENNReal.ofReal_mul hκ₁0.le]
  have htop : IsAtom m β p q r ∞ fun z => ((κ₁ * g z : ℝ) : 𝕜) := by
    refine ⟨(RCLike.continuous_ofReal.measurable.comp
      (hg.const_mul κ₁)).aestronglyMeasurable, corner (unitCube n), _, hρ, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_halfSpace] with z hz hzt
      have : z ∉ slab n m j := by
        intro hzs
        obtain ⟨Q, hQ⟩ := exists_mem_whitneyBox hm hz.1
        obtain ⟨h1, h2⟩ := (mem_slab_iff hm hj hQ).1 hzs
        exact hzt (whitneyBox_subset_tent hm (by rw [h1]; exact hj) h2 hQ)
      simp [hsupp z this]
    · rw [nrm_top]
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
      simp_rw [hen]
      rw [lusin_const_mul hq hr ofReal_ne_top]
      have h3 := h' (fun z => ENNReal.ofReal (g z)) j hcoef (fun Q hQ => coef_eq_zero hr fun z hz => by
        have : z ∉ slab n m j := fun h => hQ ((mem_slab_iff hm hj hz).1 h).1
        simp [hsupp z this]) x
      calc _ ≤ ENNReal.ofReal κ₁ * ENNReal.ofReal C := by gcongr; exact h3.trans hCC
        _ = W ^ (-p⁻¹) := by
          rw [← ENNReal.ofReal_mul hκ₁0.le, hκ₁, div_mul_cancel₀ _ hC0.ne', ofReal_toReal hWpt]
        _ = _ := by simp [hW]
  have := htop.of_top (𝕜 := 𝕜) hm hq hr hs
  refine (congrArg (IsAtom m β p q r s) ?_).mp this
  funext z
  rw [smul_eq_mul, hκ₂]
  push_cast
  ring

/-- The coefficient at the unit cube is controlled by the quasi-norm. -/
theorem exists_coef_unit_le [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ F : ℝ × Space n → ℝ≥0∞,
      coef m β q r F (unitCube n) ≤ C * tentNorm m β (ENNReal.ofReal p) q r F := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  obtain ⟨C, hC, h⟩ := exists_coef_le (n := n) hm β hq hr
  set D : ℝ≥0∞ := ENNReal.ofReal ((2 ^ n) ^ n) with hD
  have hDt : D ^ p⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ofReal_ne_top
  refine ⟨D ^ p⁻¹ * C, ENNReal.mul_ne_top hDt hC, fun F => ?_⟩
  obtain ⟨e, he⟩ := h F (unitCube n)
  set A := carrier (sub (unitCube n) e) with hA
  have h1 : ∀ x ∈ A, coef m β q r F (unitCube n) ≤ C * lusin m β q r F x := fun x hx =>
    (he x hx).trans (by
      gcongr
      exact nrm_mono_measure (Measure.restrict_mono_set _ (window_subset m _)) _)
  have h2 := le_nrm_of_le hp' (measurableSet_carrier _) (volume_carrier_ne_zero _) h1
  rw [toReal_ofReal hp.le] at h2
  have h3 : D * volume A = 1 := by rw [hA, ← volume_sub, volume_unitCube]
  calc coef m β q r F (unitCube n)
      = D ^ p⁻¹ * (coef m β q r F (unitCube n) * volume A ^ p⁻¹) := by
        rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), h3, one_rpow, mul_one]
    _ ≤ D ^ p⁻¹ * (C * tentNorm m β (ENNReal.ofReal p) q r F) := by
        refine mul_le_mul_right ?_ _
        refine h2.trans ((nrm_mono_measure Measure.restrict_le_self _).trans ?_)
        rw [nrm_const_mul hp' hC]; rfl
    _ = _ := by rw [mul_assoc]

/-- Comparison of powers of large integers. -/
theorem exponent_le_of_bound {a b : ℝ} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ N : ℕ, 0 < N → (N : ℝ≥0∞) ^ a ≤ K * (N : ℝ≥0∞) ^ b) : a ≤ b := by
  by_contra! hab
  have hpos : 0 < a - b := sub_pos.2 hab
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hpos.le) hK : K ^ (a - b)⁻¹ ≠ ∞)
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp [h0] at hN
    · exact h0
  have hN' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN0.ne'
  have h1 : (N : ℝ≥0∞) ^ (a - b) ≤ K := by
    rw [ENNReal.rpow_sub _ _ hN' (natCast_ne_top N)]
    exact ENNReal.div_le_of_le_mul (h N hN0)
  have h2 : K < (N : ℝ≥0∞) ^ (a - b) := (ENNReal.rpow_inv_lt_iff hpos).1 hN
  exact absurd h1 (not_le.2 h2)

/-- The function which equals `2^{jm(β-1/q)}` in the layer of index `j` over the unit cube. -/
noncomputable def layerFn (n : ℕ) (m β : ℝ) (q : ℝ≥0∞) (j : ℤ) : ℝ × Space n → ℝ :=
  (slab n m j).indicator fun _ => (2 ^ ((j : ℝ) * m)) ^ (β - q.toReal⁻¹)

theorem layerFn_nonneg (m β : ℝ) (q : ℝ≥0∞) (j : ℤ) (z : ℝ × Space n) : 0 ≤ layerFn n m β q j z :=
  indicator_nonneg (fun _ _ => by positivity) z

theorem measurable_layerFn (m β : ℝ) (q : ℝ≥0∞) (j : ℤ) : Measurable (layerFn n m β q j) :=
  measurable_const.indicator (measurableSet_slab m j)

theorem coef_layerFn {m : ℝ} (hm : 0 < m) (β : ℝ) {q r : ℝ≥0∞} (hr : r ≠ 0) {j : ℤ} (hj : j ≤ 0)
    (Q : Cube n) [Decidable (Q.1 = j ∧ carrier Q ⊆ carrier (unitCube n))] :
    coef m β q r (fun z => ENNReal.ofReal (layerFn n m β q j z)) Q
      = if Q.1 = j ∧ carrier Q ⊆ carrier (unitCube n) then 1 else 0 := by
  split_ifs with h
  · refine coef_of_const hm hr fun z hz => ?_
    rw [layerFn, indicator_of_mem ((mem_slab_iff hm hj hz).2 h), height, side_rpow, h.1]
  · refine coef_eq_zero hr fun z hz => ?_
    rw [layerFn, indicator_of_notMem fun h' => h ((mem_slab_iff hm hj hz).1 h')]; simp

/-- The synthesis inequality for finite sums of atoms with coefficients one. -/
def FiniteSynthesis (n : ℕ) (m β p : ℝ) (q r s : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ) (a : Fin N → ℝ × Space n → 𝕜), (∀ i, IsAtom m β p q r s (a i)) →
    tentNormOf m β (ENNReal.ofReal p) q r (fun z => ∑ i, a i z) ≤ C * (N : ℝ≥0∞) ^ p⁻¹

variable {𝕜}

theorem enorm_sum_ofReal {N : ℕ} {κ : ℝ} (hκ : 0 < κ) {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ‖∑ i, ((κ * g i : ℝ) : 𝕜)‖ₑ = ENNReal.ofReal κ * ENNReal.ofReal (∑ i, g i) := by
  rw [← ENNReal.ofReal_mul hκ.le, Finset.mul_sum, ← ofReal_norm]
  congr 1
  rw [← RCLike.ofReal_sum, RCLike.norm_ofReal, abs_of_nonneg]
  exact Finset.sum_nonneg fun i _ => mul_nonneg hκ.le (hg i)

/-- A lower bound for the sums of layer atoms, in the form used below. -/
theorem FiniteSynthesis.bound {m β p : ℝ} {q r s : ℝ≥0∞} [NeZero n] (hm : 0 < m)
    (hp : 0 < p) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (h : FiniteSynthesis 𝕜 n m β p q r s) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ) (j : Fin N → ℤ) (g : Fin N → ℝ × Space n → ℝ),
      (∀ i, j i ≤ 0) → (∀ i, Measurable (g i)) → (∀ i z, 0 ≤ g i z) →
      (∀ i z, z ∉ slab n m (j i) → g i z = 0) →
      (∀ i Q, coef m β q r (fun z => ENNReal.ofReal (g i z)) Q ≤ 1) →
      tentNorm m β (ENNReal.ofReal p) q r (fun z => ENNReal.ofReal (∑ i, g i z))
        ≤ C * (N : ℝ≥0∞) ^ p⁻¹ := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨κ, hκ, hat⟩ := exists_layer_atom (n := n) 𝕜 hm β p hq hr hs
  have hκ' : ENNReal.ofReal κ ≠ 0 := by simpa using hκ
  refine ⟨(ENNReal.ofReal κ)⁻¹ * C, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hκ') hC,
    fun N j g hj hg hg0 hsupp hcoef => ?_⟩
  have h1 := h N (fun i z => ((κ * g i z : ℝ) : 𝕜)) fun i =>
    hat (g i) (j i) (hj i) (hg i) (hg0 i) (hsupp i) (hcoef i)
  unfold tentNormOf at h1
  simp_rw [enorm_sum_ofReal hκ fun i => hg0 i _] at h1
  rw [tentNorm_const_mul hp' hq hr ofReal_ne_top] at h1
  calc _ = (ENNReal.ofReal κ)⁻¹ * (ENNReal.ofReal κ * tentNorm m β (ENNReal.ofReal p) q r
        fun z => ENNReal.ofReal (∑ i, g i z)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hκ' ofReal_ne_top, one_mul]
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- `N` copies of one atom: the synthesis inequality requires `p ≤ 1`. -/
theorem FiniteSynthesis.le_one [NeZero n] {m β p : ℝ} {q r s : ℝ≥0∞} (hm : 0 < m)
    (hp : 0 < p) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (h : FiniteSynthesis 𝕜 n m β p q r s) :
    p ≤ 1 := by
  classical
  obtain ⟨C, hC, h1⟩ := h.bound hm hp hq hr hs
  obtain ⟨D, hD, h2⟩ := exists_coef_unit_le (n := n) hm β hp hq hr
  have h3 : (1 : ℝ) ≤ p⁻¹ := by
    refine exponent_le_of_bound (ENNReal.mul_ne_top hD hC) fun N _ => ?_
    have h4 := h1 N (fun _ => 0) (fun _ => layerFn n m β q 0) (fun _ => le_rfl)
      (fun _ => measurable_layerFn m β q 0) (fun _ => layerFn_nonneg m β q 0)
      (fun _ z hz => indicator_of_notMem hz _)
      (fun _ Q => by rw [coef_layerFn hm β hr le_rfl]; split_ifs <;> simp)
    have h5 : (fun z => ENNReal.ofReal (∑ _i : Fin N, layerFn n m β q 0 z))
        = fun z => (N : ℝ≥0∞) * ENNReal.ofReal (layerFn n m β q 0 z) := by
      funext z
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    rw [h5, tentNorm_const_mul (by simpa using hp) hq hr (natCast_ne_top N)] at h4
    have h6 := h2 fun z => ENNReal.ofReal (layerFn n m β q 0 z)
    rw [coef_layerFn hm β hr le_rfl, if_pos ⟨rfl, le_rfl⟩] at h6
    calc (N : ℝ≥0∞) ^ (1 : ℝ) = N * 1 := by rw [rpow_one, mul_one]
      _ ≤ N * (D * tentNorm m β (ENNReal.ofReal p) q r
          fun z => ENNReal.ofReal (layerFn n m β q 0 z)) := by gcongr
      _ = D * (N * tentNorm m β (ENNReal.ofReal p) q r
          fun z => ENNReal.ofReal (layerFn n m β q 0 z)) := by ring
      _ ≤ _ := by rw [mul_assoc]; gcongr
  exact (one_le_inv₀ hp).1 h3

/-- `N` layers over one cube: the synthesis inequality requires `p ≤ q`. -/
theorem FiniteSynthesis.le_q [NeZero n] {m β p : ℝ} {q r s : ℝ≥0∞} (hm : 0 < m)
    (hp : 0 < p) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (h : FiniteSynthesis 𝕜 n m β p q r s) :
    ENNReal.ofReal p ≤ q := by
  classical
  by_contra! hcon
  have hqt : q ≠ ∞ := (hcon.trans ofReal_lt_top).ne
  have hq0 := toReal_pos hq hqt
  have hqp : q.toReal < p := by rwa [← ENNReal.lt_ofReal_iff_toReal_lt hqt]
  obtain ⟨C, hC, h1⟩ := h.bound hm hp hq hr hs
  obtain ⟨D, hD, h2⟩ := exists_sq_le (n := n) hm β hq hr
  set A : ℝ≥0∞ := ENNReal.ofReal ((2 ^ n) ^ n) with hA
  have hAt : A ^ q.toReal⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ofReal_ne_top
  have h3 : q.toReal⁻¹ ≤ p⁻¹ := by
    refine exponent_le_of_bound (K := A ^ q.toReal⁻¹ * (D * C))
      (ENNReal.mul_ne_top hAt (ENNReal.mul_ne_top hD hC)) fun N _ => ?_
    have hj : ∀ i : Fin N, -((i : ℕ) : ℤ) ≤ 0 := fun i => by omega
    have h4 := h1 N (fun i => -((i : ℕ) : ℤ)) (fun i => layerFn n m β q (-((i : ℕ) : ℤ))) hj
      (fun i => measurable_layerFn m β q _) (fun i => layerFn_nonneg m β q _)
      (fun i z hz => indicator_of_notMem hz _)
      (fun i Q => by rw [coef_layerFn hm β hr (hj i)]; split_ifs <;> simp)
    set F : ℝ × Space n → ℝ≥0∞ :=
      fun z => ENNReal.ofReal (∑ i : Fin N, layerFn n m β q (-((i : ℕ) : ℤ)) z) with hF
    have hFm : Measurable F := (Finset.measurable_fun_sum _ fun i _ =>
      measurable_layerFn m β q _).ennreal_ofReal
    obtain ⟨e, he⟩ := h2 F
    have hco : ∀ (i : Fin N) (Q : Cube n), Q.1 = -((i : ℕ) : ℤ) →
        carrier Q ⊆ carrier (unitCube n) → 1 ≤ coef m β q r F Q := by
      intro i Q hQ hQu
      have h5 := coef_layerFn (q := q) hm β hr (hj i) Q
      rw [if_pos ⟨hQ, hQu⟩] at h5
      rw [← h5]
      refine coef_mono fun z _ => ENNReal.ofReal_le_ofReal ?_
      exact Finset.single_le_sum (f := fun i : Fin N => layerFn n m β q (-((i : ℕ) : ℤ)) z)
        (fun i _ => layerFn_nonneg m β q _ z) (Finset.mem_univ i)
    set J := carrier (unitCube n) with hJ
    set act : Set (Cube n) := {Q | (∃ i : Fin N, Q.1 = -((i : ℕ) : ℤ)) ∧ carrier Q ⊆ J} with hact
    -- the number of layers is recovered from the dyadic functional
    have h6 : (N : ℝ≥0∞) ≤ A * ∫⁻ x in J, sq q (fun Q => carrier (sub Q (e Q)))
        (coef m β q r F) x ^ q.toReal := by
      calc (N : ℝ≥0∞) = ∫⁻ _x in J, (N : ℝ≥0∞) := by
            rw [setLIntegral_const, hJ, volume_unitCube, mul_one]
        _ ≤ ∫⁻ x, ∑' Q : Cube n, (carrier Q).indicator (fun _ => act.indicator 1 Q) x := by
            rw [← lintegral_indicator (measurableSet_carrier _)]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ J
            · rw [indicator_of_mem hx]
              set T : Finset (Cube n) := Finset.univ.image fun i : Fin N =>
                cubeAt (-((i : ℕ) : ℤ)) x with hT
              have hcard : T.card = N := by
                rw [hT, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
                intro i i' h
                have := congrArg Prod.fst h
                simp only [cubeAt, neg_inj, Nat.cast_inj] at this
                exact Fin.ext this
              refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum T)
              rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
              · simp [hcard]
              · intro Q hQ
                obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
                have hxQ := mem_cubeAt (-((i : ℕ) : ℤ)) x
                have : cubeAt (-((i : ℕ) : ℤ)) x ∈ act :=
                  ⟨⟨i, rfl⟩, carrier_subset (hj i) hxQ hx⟩
                simp [hxQ, this]
            · rw [indicator_of_notMem hx]; exact zero_le
        _ = ∑' Q : Cube n, act.indicator 1 Q * volume (carrier Q) := by
            rw [lintegral_tsum fun Q =>
              (measurable_const.indicator (measurableSet_carrier Q)).aemeasurable]
            exact tsum_congr fun Q => lintegral_indicator_const (measurableSet_carrier Q) _
        _ ≤ ∑' Q : Cube n, A * ∫⁻ x in J, (carrier (sub Q (e Q))).indicator
              (fun _ => coef m β q r F Q ^ q.toReal) x := by
            refine ENNReal.tsum_le_tsum fun Q => ?_
            by_cases hQ : Q ∈ act
            · obtain ⟨⟨i, hi⟩, hQJ⟩ := hQ
              have h7 : (1 : ℝ≥0∞) ≤ coef m β q r F Q ^ q.toReal :=
                ENNReal.one_le_rpow (hco i Q hi hQJ) hq0
              rw [indicator_of_mem (show Q ∈ act from ⟨⟨i, hi⟩, hQJ⟩), Pi.one_apply, one_mul,
                volume_sub Q (e Q)]
              gcongr
              rw [lintegral_indicator_const (measurableSet_carrier _),
                Measure.restrict_apply (measurableSet_carrier _),
                inter_eq_left.2 ((sub_subset Q (e Q)).trans hQJ)]
              exact le_mul_of_one_le_left (zero_le) h7
            · simp [hQ]
        _ = _ := by
            rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun Q =>
              (measurable_const.indicator (measurableSet_carrier _)).aemeasurable]
            congr 1
            refine lintegral_congr fun x => ?_
            rw [sq, nrm_rpow hq hqt, lintegral_count]
            refine tsum_congr fun Q => ?_
            by_cases hx : x ∈ carrier (sub Q (e Q)) <;> simp [hx, hq0]
    have h8 : ∫⁻ x in J, sq q (fun Q => carrier (sub Q (e Q))) (coef m β q r F) x ^ q.toReal
        ≤ (D * tentNorm m β (ENNReal.ofReal p) q r F) ^ q.toReal := by
      have hLm := measurable_lusin m β q hr hFm
      have h9 := nrm_le_nrm_mul (μ := volume) hq hcon.le
        (hLm.indicator (measurableSet_carrier (unitCube n))).aemeasurable
        (measurableSet_carrier (unitCube n)) (fun x hx => indicator_of_notMem hx _)
      rw [volume_unitCube, one_rpow, mul_one, ← nrm_restrict hq (measurableSet_carrier _)] at h9
      have h10 : nrm q (volume.restrict J) (lusin m β q r F)
          ≤ tentNorm m β (ENNReal.ofReal p) q r F :=
        h9.trans (nrm_mono fun x => indicator_le_self' (fun _ _ => zero_le) x)
      calc _ ≤ ∫⁻ x in J, (D * lusin m β q r F x) ^ q.toReal :=
            lintegral_mono fun x => ENNReal.rpow_le_rpow (he x) hq0.le
        _ = nrm q (volume.restrict J) (fun x => D * lusin m β q r F x) ^ q.toReal :=
            (nrm_rpow hq hqt _).symm
        _ ≤ _ := by rw [nrm_const_mul hq hD]; gcongr
    calc (N : ℝ≥0∞) ^ q.toReal⁻¹
        ≤ (A * (D * tentNorm m β (ENNReal.ofReal p) q r F) ^ q.toReal) ^ q.toReal⁻¹ := by
          gcongr; exact h6.trans (by gcongr)
      _ = A ^ q.toReal⁻¹ * (D * tentNorm m β (ENNReal.ofReal p) q r F) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hq0.ne', rpow_one]
      _ ≤ A ^ q.toReal⁻¹ * (D * (C * (N : ℝ≥0∞) ^ p⁻¹)) := by gcongr
      _ = _ := by ring
  exact absurd ((inv_le_inv₀ hq0 hp).1 h3) (not_le.2 hqp)

/-- The time interval number `i` of `N` equal parts of `(2^{-m}, 1]`. -/
noncomputable def timePart (m : ℝ) (N : ℕ) (i : ℕ) : Set ℝ :=
  Ioc (2 ^ (-m) + i * ((1 - 2 ^ (-m)) / N)) (2 ^ (-m) + (i + 1) * ((1 - 2 ^ (-m)) / N))

theorem timePart_subset {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i < N) :
    timePart m N i ⊆ Ioc (2 ^ (-m)) 1 := by
  have h1 := sub_pos.2 (two_rpow_neg_lt_one hm)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  refine Ioc_subset_Ioc (le_add_of_nonneg_right (by positivity)) ?_
  calc (2 : ℝ) ^ (-m) + (i + 1) * ((1 - 2 ^ (-m)) / N)
      ≤ 2 ^ (-m) + N * ((1 - 2 ^ (-m)) / N) := by gcongr
    _ = 1 := by field_simp; ring

theorem exists_mem_timePart {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Ioc ((2 : ℝ) ^ (-m)) 1) : ∃ i : Fin N, t ∈ timePart m N i := by
  have h1 := sub_pos.2 (two_rpow_neg_lt_one hm)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set δ := (1 - (2 : ℝ) ^ (-m)) / N with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (k : ℝ) * δ < t - 2 ^ (-m) ∧ t - 2 ^ (-m) ≤ (k + 1) * δ := by
    have hpos : 0 < (t - 2 ^ (-m)) / δ := div_pos (sub_pos.2 ht.1) hδ0
    refine ⟨⌈(t - 2 ^ (-m)) / δ⌉₊ - 1, ?_, ?_⟩
    · have h3 : 0 < ⌈(t - 2 ^ (-m)) / δ⌉₊ := Nat.ceil_pos.2 hpos
      rw [Nat.cast_sub h3, Nat.cast_one, ← lt_div_iff₀ hδ0]
      have := Nat.ceil_lt_add_one hpos.le
      linarith
    · have h3 : 0 < ⌈(t - 2 ^ (-m)) / δ⌉₊ := Nat.ceil_pos.2 hpos
      rw [Nat.cast_sub h3, Nat.cast_one, sub_add_cancel, ← div_le_iff₀ hδ0]
      exact Nat.le_ceil _
  have hkN : k < N := by
    by_contra! hcon
    have h3 : (N : ℝ) * δ ≤ k * δ := by gcongr
    have h4 : (N : ℝ) * δ = 1 - 2 ^ (-m) := by rw [hδ]; field_simp
    linarith [ht.2]
  exact ⟨⟨k, hkN⟩, by constructor <;> simp only <;> linarith⟩

/-- `N` disjoint pieces of one Whitney box: the synthesis inequality requires `p ≤ r`. -/
theorem FiniteSynthesis.le_r [NeZero n] {m β p : ℝ} {q r s : ℝ≥0∞} (hm : 0 < m)
    (hp : 0 < p) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (h : FiniteSynthesis 𝕜 n m β p q r s) :
    ENNReal.ofReal p ≤ r := by
  classical
  by_cases hrt : r = ∞
  · rw [hrt]; exact le_top
  have hr0 := toReal_pos hr hrt
  have hc := sub_pos.2 (two_rpow_neg_lt_one hm)
  obtain ⟨C, hC, h1⟩ := h.bound hm hp hq hr hs
  obtain ⟨D, hD, h2⟩ := exists_coef_unit_le (n := n) hm β hp hq hr
  have hbox : whitneyBox m (unitCube n) = Ioc ((2 : ℝ) ^ (-m)) 1 ×ˢ carrier (unitCube n) := by
    rw [whitneyBox, side_unitCube]; simp
  have hslab : whitneyBox m (unitCube n) = slab n m 0 := by
    rw [hbox, slab]; simp
  have hh : height m (unitCube n) = 1 := by rw [height, side_unitCube, Real.one_rpow]
  have hcoef : ∀ F, coef m β q r F (unitCube n) = avg r volume (whitneyBox m (unitCube n)) F := by
    intro F; rw [coef, hh]; simp
  have h3 : r.toReal⁻¹ ≤ p⁻¹ := by
    refine exponent_le_of_bound (ENNReal.mul_ne_top hD hC) fun N hN => ?_
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set P : Fin N → Set (ℝ × Space n) := fun i => timePart m N i ×ˢ carrier (unitCube n) with hP
    have hPm : ∀ i, MeasurableSet (P i) := fun i =>
      measurableSet_Ioc.prod (measurableSet_carrier _)
    have hPb : ∀ i, P i ⊆ whitneyBox m (unitCube n) := fun i => by
      rw [hbox]; exact prod_mono (timePart_subset hm hN i.2) le_rfl
    set c : ℝ := (N : ℝ) ^ r.toReal⁻¹ with hc'
    have hc0 : 0 ≤ c := by positivity
    have hcE : ENNReal.ofReal c = (N : ℝ≥0∞) ^ r.toReal⁻¹ := by
      rw [hc', ← ENNReal.ofReal_rpow_of_nonneg hN'.le (by positivity), ENNReal.ofReal_natCast]
    set g : Fin N → ℝ × Space n → ℝ := fun i => (P i).indicator fun _ => c with hg
    have hg0 : ∀ i z, 0 ≤ g i z := fun i z => indicator_nonneg (fun _ _ => hc0) z
    have hvol : ∀ i, avgMeasure volume (whitneyBox m (unitCube n)) (P i) = (N : ℝ≥0∞)⁻¹ := by
      intro i
      rw [avgMeasure, Measure.smul_apply, Measure.restrict_apply (hPm i), inter_eq_left.2 (hPb i),
        hbox, hP]
      simp only
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, volume_unitCube, mul_one,
        mul_one, Real.volume_Ioc, timePart, Real.volume_Ioc, smul_eq_mul,
        show (2 : ℝ) ^ (-m) + ((i : ℕ) + 1) * ((1 - 2 ^ (-m)) / N)
          - (2 ^ (-m) + (i : ℕ) * ((1 - 2 ^ (-m)) / N)) = (1 - 2 ^ (-m)) * (N : ℝ)⁻¹ by ring,
        ENNReal.ofReal_mul hc.le, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hc)
          ofReal_ne_top, one_mul, ENNReal.ofReal_inv_of_pos hN', ENNReal.ofReal_natCast]
    have hone : ∀ i Q, coef m β q r (fun z => ENNReal.ofReal (g i z)) Q ≤ 1 := by
      intro i Q
      by_cases hQ : Q = unitCube n
      · subst hQ
        rw [hcoef, avg]
        refine (nrm_le_of_le (c := ENNReal.ofReal c) hr (hPm i) (fun z hz => by simp [hg, hz])
          (fun z hz => by simp [hg, hz])).trans (le_of_eq ?_)
        rw [hvol, hcE, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_inv_cancel (by exact_mod_cast hN.ne') (natCast_ne_top N), one_rpow]
      · rw [coef_eq_zero hr fun z hz => ?_]
        · exact zero_le
        · have : z ∉ P i := fun h => hQ (whitneyBox_unique hm hz (hPb i h))
          simp [hg, this]
    have h4 := h1 N (fun _ => 0) g (fun _ => le_rfl) (fun i => measurable_const.indicator (hPm i)) hg0
      (fun i z hz => indicator_of_notMem (fun h => hz (hslab ▸ hPb i h)) _) hone
    calc (N : ℝ≥0∞) ^ r.toReal⁻¹
        = avg r volume (whitneyBox m (unitCube n)) fun _ => ENNReal.ofReal c := by
          rw [avg_const hr (measurableSet_whitneyBox m _) (volume_whitneyBox_ne_zero hm _)
            (volume_whitneyBox_ne_top m _), hcE]
      _ ≤ coef m β q r (fun z => ENNReal.ofReal (∑ i, g i z)) (unitCube n) := by
          rw [hcoef]
          refine avg_mono (measurableSet_whitneyBox m _) fun z hz => ENNReal.ofReal_le_ofReal ?_
          rw [hbox] at hz
          obtain ⟨i, hi⟩ := exists_mem_timePart hm hN hz.1
          have h5 : g i z = c := indicator_of_mem (show z ∈ P i from ⟨hi, hz.2⟩) _
          rw [← h5]
          exact Finset.single_le_sum (f := fun i => g i z) (fun i _ => hg0 i z) (Finset.mem_univ i)
      _ ≤ D * tentNorm m β (ENNReal.ofReal p) q r fun z => ENNReal.ofReal (∑ i, g i z) := h2 _
      _ ≤ _ := by rw [mul_assoc]; gcongr
  rw [ENNReal.ofReal_le_iff_le_toReal hrt]
  exact (inv_le_inv₀ hr0 hp).1 h3

/-- **Necessity and sufficiency.** Let `0 < p < ∞`, `0 < q, r ≤ ∞` and `p ≤ s ≤ ∞`. Finite sums of `N` atoms
have quasi-norm at most `C N^{1/p}` if and only if `p ≤ min(1, q, r)`. -/
theorem finiteSynthesis_iff [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    {q r s : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0) (hs : ENNReal.ofReal p ≤ s) :
    FiniteSynthesis 𝕜 n m β p q r s ↔ p ≤ 1 ∧ ENNReal.ofReal p ≤ q ∧ ENNReal.ofReal p ≤ r := by
  have hs0 : s ≠ 0 := fun h => (by simpa using hp : ENNReal.ofReal p ≠ 0)
    (le_antisymm (h ▸ hs) bot_le)
  refine ⟨fun h => ⟨h.le_one hm hp hq hr hs0, h.le_q hm hp hq hr hs0, h.le_r hm hp hq hr hs0⟩,
    fun ⟨h1, h2, h3⟩ => ⟨(3 ^ n) ^ (p⁻¹ - s.toReal⁻¹), ?_, fun N a ha => ?_⟩⟩
  · have hle : s.toReal⁻¹ ≤ p⁻¹ := by
      by_cases hst : s = ∞
      · simp [hst, hp.le]
      · refine inv_anti₀ hp ?_
        rw [← toReal_ofReal hp.le]; exact toReal_mono hst hs
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hle) (by finiteness)
  · have := synthesis (𝕜 := 𝕜) (l := fun _ : Fin N => 1) hm hp h1 h2 h3 hs ha
      (f := fun z => ∑ i, a i z) (Eventually.of_forall fun z => by
        simpa using hasSum_fintype fun i => a i z)
    simpa using this

end WhitneyTentSpaces
