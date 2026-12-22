import WhitneyTentSpaces.PowerNorms

/-! # Dyadic cubes, Whitney boxes and Whitney regions -/

open MeasureTheory ENNReal Set

namespace WhitneyTentSpaces

/-- Euclidean space of dimension `n`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A dyadic cube is given by its generation `j` and its position `z`; it is the cube with side
`2^j` and lower corner `2^j z`. -/
abbrev Cube (n : ℕ) := ℤ × (Fin n → ℤ)

variable {n : ℕ}

/-- The side length `2^j`. -/
noncomputable def side (Q : Cube n) : ℝ := 2 ^ Q.1

/-- The set of points of a dyadic cube. -/
def carrier (Q : Cube n) : Set (Space n) :=
  {x | ∀ i, side Q * Q.2 i ≤ x i ∧ x i < side Q * (Q.2 i + 1)}

/-- The points with distance at most `K` side lengths from the lower corner, in the maximum norm. -/
def near (K : ℝ) (Q : Cube n) : Set (Space n) := {x | ∀ i, |x i - side Q * Q.2 i| ≤ K * side Q}

/-- The cube of generation `j` which contains `x`. -/
noncomputable def cubeAt (j : ℤ) (x : Space n) : Cube n := (j, fun i => ⌊x i / 2 ^ j⌋)

theorem side_pos (Q : Cube n) : 0 < side Q := by unfold side; positivity

theorem mem_carrier_iff (Q : Cube n) (x : Space n) : x ∈ carrier Q ↔ cubeAt Q.1 x = Q := by
  have hs := side_pos Q
  have : cubeAt Q.1 x = Q ↔ ∀ i, ⌊x i / side Q⌋ = Q.2 i := by
    rw [cubeAt, Prod.ext_iff]; simp [funext_iff, side]
  rw [this]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs, mul_comm, mul_comm (side Q) ((Q.2 i : ℝ) + 1)]

theorem mem_cubeAt (j : ℤ) (x : Space n) : x ∈ carrier (cubeAt j x) := by
  rw [mem_carrier_iff]; rfl

theorem cubeAt_eq_of_mem {Q : Cube n} {x y : Space n} (hx : x ∈ carrier Q) (hy : y ∈ carrier Q)
    {j : ℤ} (hj : Q.1 ≤ j) : cubeAt j x = cubeAt j y := by
  obtain ⟨k, rfl⟩ := Int.le.dest hj
  rw [mem_carrier_iff] at hx hy
  have h : ∀ z : Space n, ∀ i, ⌊z i / 2 ^ (Q.1 + (k : ℤ))⌋ = ⌊z i / 2 ^ Q.1⌋ / ((2 ^ k : ℕ) : ℤ) := by
    intro z i
    rw [← Int.floor_div_natCast, zpow_add₀ two_ne_zero, div_div]
    push_cast
    rw [zpow_natCast]
  have hx' : ∀ i, ⌊x i / 2 ^ Q.1⌋ = Q.2 i := fun i => congrFun (congrArg Prod.snd hx) i
  have hy' : ∀ i, ⌊y i / 2 ^ Q.1⌋ = Q.2 i := fun i => congrFun (congrArg Prod.snd hy) i
  unfold cubeAt
  congr 1
  funext i
  rw [h, h, hx', hy']

/-- Dyadic cubes are nested. -/
theorem carrier_subset {Q R : Cube n} (h : Q.1 ≤ R.1) {x : Space n} (hQ : x ∈ carrier Q)
    (hR : x ∈ carrier R) : carrier Q ⊆ carrier R := by
  intro y hy
  rw [mem_carrier_iff] at hR ⊢
  rw [cubeAt_eq_of_mem hy hQ h, hR]

theorem carrier_nonempty (Q : Cube n) : (carrier Q).Nonempty := by
  refine ⟨WithLp.toLp 2 fun i => side Q * Q.2 i, fun i => ?_⟩
  have := side_pos Q
  simp only
  constructor <;> nlinarith

theorem carrier_subset_near (Q : Cube n) : carrier Q ⊆ near 1 Q := by
  intro x hx i
  have := hx i
  have hs := side_pos Q
  rw [abs_le]; constructor <;> nlinarith

theorem near_mono {K L : ℝ} (h : K ≤ L) (Q : Cube n) : near K Q ⊆ near L Q := fun _ hx i =>
  (hx i).trans (mul_le_mul_of_nonneg_right h (side_pos Q).le)

theorem carrier_eq_preimage (Q : Cube n) : carrier Q =
    (WithLp.ofLp : Space n → Fin n → ℝ) ⁻¹'
      univ.pi fun i => Ico (side Q * Q.2 i) (side Q * (Q.2 i + 1)) := by
  ext x; simp [carrier, mem_pi]

theorem near_eq_preimage (K : ℝ) (Q : Cube n) : near K Q =
    (WithLp.ofLp : Space n → Fin n → ℝ) ⁻¹'
      univ.pi fun i => Icc (side Q * Q.2 i - K * side Q) (side Q * Q.2 i + K * side Q) := by
  ext x
  simp only [near, mem_setOf_eq, mem_preimage, mem_pi, mem_univ, forall_true_left, mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurableSet_carrier (Q : Cube n) : MeasurableSet (carrier Q) := by
  rw [carrier_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin n)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

theorem measurableSet_near (K : ℝ) (Q : Cube n) : MeasurableSet (near K Q) := by
  rw [near_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin n)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

theorem volume_carrier (Q : Cube n) : volume (carrier Q) = ENNReal.ofReal (side Q ^ n) := by
  rw [carrier_eq_preimage, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico]
  rw [Finset.prod_congr rfl fun i _ => by
    rw [show side Q * ((Q.2 i : ℝ) + 1) - side Q * Q.2 i = side Q by ring]]
  simp [ENNReal.ofReal_pow (side_pos Q).le]

theorem volume_near {K : ℝ} (hK : 0 ≤ K) (Q : Cube n) :
    volume (near K Q) = ENNReal.ofReal ((2 * K) ^ n) * volume (carrier Q) := by
  have hs := side_pos Q
  rw [volume_carrier, near_eq_preimage, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [Finset.prod_congr rfl fun i _ => by
    rw [show side Q * (Q.2 i : ℝ) + K * side Q - (side Q * Q.2 i - K * side Q)
      = 2 * K * side Q by ring]]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_pow]

theorem volume_carrier_ne_zero (Q : Cube n) : volume (carrier Q) ≠ 0 := by
  rw [volume_carrier]
  have := side_pos Q
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

theorem volume_carrier_ne_top (Q : Cube n) : volume (carrier Q) ≠ ∞ := by
  rw [volume_carrier]; exact ofReal_ne_top

/-! ### Averages -/

section Average

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The normalised restriction of the measure `μ` to the set `S`. -/
noncomputable def avgMeasure (μ : Measure α) (S : Set α) : Measure α := (μ S)⁻¹ • μ.restrict S

/-- The `L^r`-average of `F` over `S`; the essential supremum for `r = ∞`. -/
noncomputable def avg (r : ℝ≥0∞) (μ : Measure α) (S : Set α) (F : α → ℝ≥0∞) : ℝ≥0∞ :=
  nrm r (avgMeasure μ S) F

theorem ae_avgMeasure {S : Set α} (hS : MeasurableSet S) {P : α → Prop} (h : ∀ a ∈ S, P a) :
    ∀ᵐ a ∂avgMeasure μ S, P a :=
  Measure.smul_absolutelyContinuous.ae_le ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall h))

/-- An average over a set covered by finitely many comparable sets is controlled by the average over
one of them. -/
theorem exists_avg_le {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ≥0∞} (h0 : r ≠ 0) {S : Set α}
    {P : ι → Set α} (hS : S ⊆ ⋃ i, P i) {D : ℝ≥0∞} (hD : D ≠ 0) (hD' : D ≠ ∞)
    (hP : ∀ i, μ (P i) ≠ 0) (hPS : ∀ i, μ (P i) ≤ D * μ S) (F : α → ℝ≥0∞) :
    ∃ i, avg r μ S F ≤ (D * Fintype.card ι) ^ r.toReal⁻¹ * avg r μ (P i) F := by
  refine exists_nrm_le h0 hD (ν := fun i => avgMeasure μ (P i)) ?_ F
  have hi : ∀ i, (μ S)⁻¹ ≤ D * (μ (P i))⁻¹ := by
    intro i
    have h1 := ENNReal.inv_le_inv.2 (hPS i)
    rw [ENNReal.mul_inv (Or.inl hD) (Or.inl hD')] at h1
    calc (μ S)⁻¹ = D * (D⁻¹ * (μ S)⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hD hD', one_mul]
      _ ≤ _ := by gcongr
  refine Measure.le_intro fun A hA _ => ?_
  rw [Measure.smul_apply, Measure.sum_apply _ hA, tsum_fintype, smul_eq_mul, Finset.mul_sum]
  simp only [avgMeasure, Measure.smul_apply, smul_eq_mul]
  calc (μ S)⁻¹ * μ.restrict S A ≤ (μ S)⁻¹ * ∑ i, μ.restrict (P i) A := by
        gcongr
        rw [Measure.restrict_apply hA]
        simp_rw [Measure.restrict_apply hA]
        calc μ (A ∩ S) ≤ μ (⋃ i, A ∩ P i) := measure_mono (by
              rw [← inter_iUnion]; exact inter_subset_inter_right _ hS)
          _ ≤ _ := measure_iUnion_fintype_le _ _
    _ = ∑ i, (μ S)⁻¹ * μ.restrict (P i) A := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; gcongr; exact hi i

theorem avg_le_of_subset {r : ℝ≥0∞} (h0 : r ≠ 0) {S P : Set α} (hS : S ⊆ P) {D : ℝ≥0∞}
    (hD : D ≠ 0) (hD' : D ≠ ∞) (hP : μ P ≠ 0) (hPS : μ P ≤ D * μ S) (F : α → ℝ≥0∞) :
    avg r μ S F ≤ D ^ r.toReal⁻¹ * avg r μ P F := by
  obtain ⟨_, h⟩ := exists_avg_le (ι := Unit) (P := fun _ => P) h0 (fun x hx => mem_iUnion.2 ⟨(), hS hx⟩) hD hD'
    (fun _ => hP) (fun _ => hPS) F
  simpa using h

theorem avg_mono {r : ℝ≥0∞} {S : Set α} (hS : MeasurableSet S) {F G : α → ℝ≥0∞}
    (h : ∀ a ∈ S, F a ≤ G a) : avg r μ S F ≤ avg r μ S G := nrm_mono_ae (ae_avgMeasure hS h)

theorem avg_congr {r : ℝ≥0∞} {S : Set α} (hS : MeasurableSet S) {F G : α → ℝ≥0∞}
    (h : ∀ a ∈ S, F a = G a) : avg r μ S F = avg r μ S G := nrm_congr_ae (ae_avgMeasure hS h)

theorem avg_const_mul {r : ℝ≥0∞} (h0 : r ≠ 0) {c : ℝ≥0∞} (hc : c ≠ ∞) (S : Set α)
    (F : α → ℝ≥0∞) : avg r μ S (fun a => c * F a) = c * avg r μ S F := nrm_const_mul h0 hc F

theorem avg_const {r : ℝ≥0∞} (h0 : r ≠ 0) {S : Set α} (hS : MeasurableSet S) (h1 : μ S ≠ 0)
    (h2 : μ S ≠ ∞) (c : ℝ≥0∞) : avg r μ S (fun _ => c) = c := by
  have hu : avgMeasure μ S univ = 1 := by simp [avgMeasure, ENNReal.inv_mul_cancel h1 h2]
  rw [avg, nrm_eq_eLpNorm h0 aemeasurable_const, eLpNorm_const _ h0 (fun h => by simp [h] at hu), hu]
  simp

theorem avg_eq_zero_iff {r : ℝ≥0∞} (h0 : r ≠ 0) {S : Set α} (h2 : μ S ≠ ∞) {F : α → ℝ≥0∞}
    (hF : AEMeasurable F (μ.restrict S)) : avg r μ S F = 0 ↔ ∀ᵐ a ∂μ.restrict S, F a = 0 := by
  have hF' : AEMeasurable F (avgMeasure μ S) := hF.smul_measure _
  rw [avg, nrm_eq_eLpNorm h0 hF', eLpNorm_eq_zero_iff h0]
  exact ⟨fun h => (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 h2)).ae_le h,
    fun h => Measure.smul_absolutelyContinuous.ae_le h⟩

end Average

/-! ### Whitney boxes and Whitney regions -/

/-- The Whitney box `(2^{-m} ℓ^m, ℓ^m] × Q` of a dyadic cube with side `ℓ`. -/
noncomputable def whitneyBox (m : ℝ) (Q : Cube n) : Set (ℝ × Space n) :=
  Ioc (2 ^ (-m) * side Q ^ m) (side Q ^ m) ×ˢ carrier Q

/-- The Whitney region `(2^{-m} t, t) × B(x, t^{1/m})`. -/
noncomputable def whitneyRegion (m t : ℝ) (x : Space n) : Set (ℝ × Space n) :=
  Ioo (2 ^ (-m) * t) t ×ˢ Metric.ball x (t ^ m⁻¹)

theorem measurableSet_whitneyBox (m : ℝ) (Q : Cube n) : MeasurableSet (whitneyBox m Q) :=
  measurableSet_Ioc.prod (measurableSet_carrier Q)

theorem measurableSet_whitneyRegion (m t : ℝ) (x : Space n) :
    MeasurableSet (whitneyRegion m t x) := measurableSet_Ioo.prod measurableSet_ball

theorem volume_whitneyBox (m : ℝ) (Q : Cube n) : volume (whitneyBox m Q)
    = ENNReal.ofReal ((1 - 2 ^ (-m)) * side Q ^ m) * ENNReal.ofReal (side Q ^ n) := by
  rw [whitneyBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, volume_carrier]
  congr 2; ring

theorem two_rpow_neg_lt_one {m : ℝ} (hm : 0 < m) : (2 : ℝ) ^ (-m) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

theorem volume_whitneyBox_ne_zero {m : ℝ} (hm : 0 < m) (Q : Cube n) :
    volume (whitneyBox m Q) ≠ 0 := by
  have h1 := sub_pos.2 (two_rpow_neg_lt_one hm)
  have := side_pos Q
  rw [volume_whitneyBox]
  refine mul_ne_zero ?_ ?_ <;> simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le] <;> positivity

theorem volume_whitneyBox_ne_top (m : ℝ) (Q : Cube n) : volume (whitneyBox m Q) ≠ ∞ := by
  rw [volume_whitneyBox]; exact ENNReal.mul_ne_top ofReal_ne_top ofReal_ne_top

theorem volume_ball_eq [NeZero n] (x : Space n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.ball x ρ) = ENNReal.ofReal (ρ ^ n) * volume (Metric.ball (0 : Space n) 1) := by
  rw [Measure.addHaar_ball _ _ hρ]; simp

theorem volume_unit_ball_ne_zero : volume (Metric.ball (0 : Space n) 1) ≠ 0 :=
  (Metric.measure_ball_pos _ _ one_pos).ne'

theorem volume_unit_ball_ne_top : volume (Metric.ball (0 : Space n) 1) ≠ ∞ :=
  measure_ball_lt_top.ne

theorem volume_whitneyRegion [NeZero n] (m : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Space n) :
    volume (whitneyRegion m t x) = ENNReal.ofReal ((1 - 2 ^ (-m)) * t) *
      (ENNReal.ofReal ((t ^ m⁻¹) ^ n) * volume (Metric.ball (0 : Space n) 1)) := by
  rw [whitneyRegion, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    volume_ball_eq _ (by positivity)]
  congr 2; ring

theorem side_rpow (m : ℝ) (Q : Cube n) : side Q ^ m = 2 ^ ((Q.1 : ℝ) * m) := by
  rw [side, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]

theorem lower_eq (m : ℝ) (Q : Cube n) :
    2 ^ (-m) * side Q ^ m = (2 : ℝ) ^ (((Q.1 : ℝ) - 1) * m) := by
  rw [side_rpow, ← Real.rpow_add two_pos]; congr 1; ring

/-- The generation of the Whitney boxes at height `t`. -/
theorem exists_generation {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    ∃ j : ℤ, (2 : ℝ) ^ (((j : ℝ) - 1) * m) < t ∧ t ≤ 2 ^ ((j : ℝ) * m) := by
  have h1 : 1 < (2 : ℝ) ^ m := Real.one_lt_rpow one_lt_two hm
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow ht h1
  refine ⟨k + 1, ?_, ?_⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two] at hk1
    push_cast; rwa [add_sub_cancel_right, mul_comm]
  · rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two] at hk2
    rwa [mul_comm]

theorem generation_unique {m : ℝ} (hm : 0 < m) {t : ℝ} {j k : ℤ}
    (h1 : (2 : ℝ) ^ (((j : ℝ) - 1) * m) < t) (h2 : t ≤ 2 ^ ((k : ℝ) * m)) : j ≤ k := by
  have := (Real.rpow_lt_rpow_left_iff one_lt_two).1 (h1.trans_le h2)
  have := lt_of_mul_lt_mul_right this hm.le
  have : (j : ℝ) < (k + 1 : ℤ) := by push_cast; linarith
  exact Int.lt_add_one_iff.1 (by exact_mod_cast this)

/-- The Whitney boxes are pairwise disjoint. -/
theorem whitneyBox_unique {m : ℝ} (hm : 0 < m) {Q R : Cube n} {z : ℝ × Space n}
    (hQ : z ∈ whitneyBox m Q) (hR : z ∈ whitneyBox m R) : Q = R := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hQ
  obtain ⟨⟨h4, h5⟩, h6⟩ := hR
  rw [lower_eq] at h1 h4
  rw [side_rpow] at h2 h5
  have : Q.1 = R.1 := le_antisymm (generation_unique hm h1 h5) (generation_unique hm h4 h2)
  rw [mem_carrier_iff] at h3 h6
  rw [← h3, ← h6, this]

/-- The Whitney boxes cover the upper half-space. -/
theorem exists_mem_whitneyBox {m : ℝ} (hm : 0 < m) {z : ℝ × Space n} (hz : 0 < z.1) :
    ∃ Q, z ∈ whitneyBox m Q := by
  obtain ⟨j, h1, h2⟩ := exists_generation hm hz
  refine ⟨cubeAt j z.2, ⟨?_, ?_⟩, mem_cubeAt j z.2⟩
  · rw [lower_eq]; exact h1
  · rw [side_rpow]; exact h2

theorem pos_of_mem_whitneyBox {m : ℝ} {Q : Cube n} {z : ℝ × Space n} (hz : z ∈ whitneyBox m Q) :
    0 < z.1 := by
  have := side_pos Q
  exact lt_trans (by positivity) hz.1.1

end WhitneyTentSpaces
