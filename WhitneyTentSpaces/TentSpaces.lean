import WhitneyTentSpaces.Aperture

/-! # Weighted tent spaces with Whitney averages

For `0 < p < ∞`, `0 < q, r ≤ ∞`, `β ∈ ℝ` and the homogeneity `m > 0` the quasi-norm of
`T^{p,q,r}_β` is the norm in `L^p(ℝⁿ; L^q((0,∞), dt))` of `t^{-β} W_r f(t,x)`, where `W_r f(t,x)` is the
`L^r`-average of `f` over the Whitney region `(2^{-m}t, t) × B(x, t^{1/m})`. -/

open MeasureTheory ENNReal Set

namespace WhitneyTentSpaces

variable {n : ℕ}

/-- The Whitney average `W_r F(t,x)`. -/
noncomputable def whitneyAvg (m : ℝ) (r : ℝ≥0∞) (F : ℝ × Space n → ℝ≥0∞) (t : ℝ) (x : Space n) :
    ℝ≥0∞ := avg r volume (whitneyRegion m t x) F

/-- The weighted Whitney average `t^{-β} W_r F(t,x)`. -/
noncomputable def weighted (m β : ℝ) (r : ℝ≥0∞) (F : ℝ × Space n → ℝ≥0∞) (t : ℝ) (x : Space n) :
    ℝ≥0∞ := ENNReal.ofReal (t ^ (-β)) * whitneyAvg m r F t x

/-- The vertical functional `(∫_0^∞ (t^{-β} W_r F(t,x))^q dt)^{1/q}`. -/
noncomputable def lusin (m β : ℝ) (q r : ℝ≥0∞) (F : ℝ × Space n → ℝ≥0∞) (x : Space n) : ℝ≥0∞ :=
  nrm q (volume.restrict (Ioi 0)) fun t => weighted m β r F t x

/-- The quasi-norm of the tent space `T^{p,q,r}_β`. -/
noncomputable def tentNorm (m β : ℝ) (p q r : ℝ≥0∞) (F : ℝ × Space n → ℝ≥0∞) : ℝ≥0∞ :=
  nrm p volume (lusin m β q r F)

/-- The upper half-space. -/
def halfSpace (n : ℕ) : Set (ℝ × Space n) := Ioi 0 ×ˢ univ

theorem measurableSet_halfSpace : MeasurableSet (halfSpace n) := measurableSet_Ioi.prod .univ

theorem whitneyRegion_subset {m t : ℝ} (ht : 0 < t) (x : Space n) :
    whitneyRegion m t x ⊆ halfSpace n := fun _ hz =>
  ⟨lt_trans (by positivity) hz.1.1, mem_univ _⟩

theorem volume_whitneyRegion_ne_zero {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (x : Space n) : volume (whitneyRegion m t x) ≠ 0 := by
  have h1 := sub_pos.2 (two_rpow_neg_lt_one hm)
  rw [whitneyRegion, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  refine mul_ne_zero ?_ (Metric.measure_ball_pos _ _ (by positivity)).ne'
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  nlinarith

theorem volume_whitneyRegion_ne_top (m t : ℝ) (x : Space n) :
    volume (whitneyRegion m t x) ≠ ∞ := by
  rw [whitneyRegion, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ofReal_ne_top measure_ball_lt_top.ne

/-- Only the values almost everywhere in the upper half-space matter. -/
theorem whitneyAvg_congr {m : ℝ} {r : ℝ≥0∞} {F G : ℝ × Space n → ℝ≥0∞}
    (h : ∀ᵐ z ∂volume.restrict (halfSpace n), F z = G z) {t : ℝ} (ht : 0 < t) (x : Space n) :
    whitneyAvg m r F t x = whitneyAvg m r G t x := by
  refine nrm_congr_ae (Measure.smul_absolutelyContinuous.ae_le ?_)
  exact (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_set _ (whitneyRegion_subset ht x))).ae_le h

theorem lusin_congr {m β : ℝ} {q r : ℝ≥0∞} {F G : ℝ × Space n → ℝ≥0∞}
    (h : ∀ᵐ z ∂volume.restrict (halfSpace n), F z = G z) : lusin m β q r F = lusin m β q r G := by
  funext x
  refine nrm_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
    fun t ht => ?_))
  rw [weighted, weighted, whitneyAvg_congr h ht]

theorem tentNorm_congr {m β : ℝ} {p q r : ℝ≥0∞} {F G : ℝ × Space n → ℝ≥0∞}
    (h : ∀ᵐ z ∂volume.restrict (halfSpace n), F z = G z) :
    tentNorm m β p q r F = tentNorm m β p q r G := by rw [tentNorm, lusin_congr h, tentNorm]

theorem lusin_mono {m β : ℝ} {q r : ℝ≥0∞} {F G : ℝ × Space n → ℝ≥0∞} (h : ∀ z, F z ≤ G z)
    (x : Space n) : lusin m β q r F x ≤ lusin m β q r G x :=
  nrm_mono fun t => by unfold weighted whitneyAvg avg; gcongr; exact nrm_mono h

theorem tentNorm_mono {m β : ℝ} {p q r : ℝ≥0∞} {F G : ℝ × Space n → ℝ≥0∞} (h : ∀ z, F z ≤ G z) :
    tentNorm m β p q r F ≤ tentNorm m β p q r G := nrm_mono (lusin_mono h)

theorem lusin_const_mul {m β : ℝ} {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (F : ℝ × Space n → ℝ≥0∞) (x : Space n) :
    lusin m β q r (fun z => c * F z) x = c * lusin m β q r F x := by
  rw [lusin, lusin, ← nrm_const_mul hq hc]
  congr 1; funext t
  rw [weighted, weighted, whitneyAvg, avg_const_mul hr hc, whitneyAvg]; ring

theorem tentNorm_const_mul {m β : ℝ} {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (F : ℝ × Space n → ℝ≥0∞) :
    tentNorm m β p q r (fun z => c * F z) = c * tentNorm m β p q r F := by
  rw [tentNorm, tentNorm, ← nrm_const_mul hp hc]
  congr 1; funext x; exact lusin_const_mul hq hr hc F x

/-! ### Measurability -/

theorem nrm_smul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞} (h0 : q ≠ 0)
    {c : ℝ≥0∞} (hc : c ≠ 0) (F : α → ℝ≥0∞) : nrm q (c • μ) F = c ^ q.toReal⁻¹ * nrm q μ F := by
  by_cases hq : q = ∞
  · subst hq
    simp only [nrm_top, toReal_top, _root_.inv_zero, rpow_zero, one_mul]
    exact le_antisymm (essSup_mono_measure Measure.smul_absolutelyContinuous)
      (essSup_mono_measure (Measure.absolutelyContinuous_smul hc))
  · have hp := toReal_pos h0 hq
    rw [nrm_of_ne_top hq, nrm_of_ne_top hq, lintegral_smul_measure, smul_eq_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le)]

/-- A jointly measurable version of the weighted Whitney average. -/
noncomputable def weightedAux (m β : ℝ) (r : ℝ≥0∞) (F : ℝ × Space n → ℝ≥0∞) (w : Space n × ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (w.2 ^ (-β)) *
    ((ENNReal.ofReal ((1 - 2 ^ (-m)) * w.2) * (ENNReal.ofReal ((w.2 ^ m⁻¹) ^ n)
      * volume (Metric.ball (0 : Space n) 1)))⁻¹ ^ r.toReal⁻¹
      * nrm r volume ((whitneyRegion m w.2 w.1).indicator F))

theorem weighted_eq_aux [NeZero n] {m β : ℝ} {r : ℝ≥0∞} (hr : r ≠ 0)
    (F : ℝ × Space n → ℝ≥0∞) {t : ℝ} (ht : 0 < t) (x : Space n) :
    weighted m β r F t x = weightedAux m β r F (x, t) := by
  rw [weighted, weightedAux, whitneyAvg, avg, avgMeasure,
    nrm_smul_measure hr (ENNReal.inv_ne_zero.2 (volume_whitneyRegion_ne_top m t x)),
    nrm_restrict hr (measurableSet_whitneyRegion m t x), volume_whitneyRegion m ht.le]

theorem measurable_weightedAux (m β : ℝ) (r : ℝ≥0∞) {F : ℝ × Space n → ℝ≥0∞}
    (hF : Measurable F) : Measurable (weightedAux m β r F) := by
  have h1 : Measurable fun w : Space n × ℝ =>
      nrm r volume ((whitneyRegion m w.2 w.1).indicator F) := by
    refine measurable_nrm (F := fun w : Space n × ℝ => (whitneyRegion m w.2 w.1).indicator F) ?_
    have hS : MeasurableSet {v : (Space n × ℝ) × (ℝ × Space n) |
        v.2 ∈ whitneyRegion m v.1.2 v.1.1} := by
      have : {v : (Space n × ℝ) × (ℝ × Space n) | v.2 ∈ whitneyRegion m v.1.2 v.1.1}
          = ({v | 2 ^ (-m) * v.1.2 < v.2.1} ∩ {v | v.2.1 < v.1.2})
            ∩ {v | dist v.2.2 v.1.1 < v.1.2 ^ m⁻¹} := by
        ext v; simp [whitneyRegion]
      rw [this]
      refine ((measurableSet_lt ?_ ?_).inter (measurableSet_lt ?_ ?_)).inter
        (measurableSet_lt ?_ ?_) <;> fun_prop
    exact (hF.comp measurable_snd).indicator hS
  unfold weightedAux
  refine Measurable.mul (by fun_prop) (Measurable.mul ?_ h1)
  fun_prop

theorem aemeasurable_weighted [NeZero n] (m β : ℝ) {r : ℝ≥0∞} (hr : r ≠ 0)
    {F : ℝ × Space n → ℝ≥0∞} (hF : Measurable F) (x : Space n) :
    AEMeasurable (fun t => weighted m β r F t x) (volume.restrict (Ioi 0)) :=
  ⟨fun t => weightedAux m β r F (x, t), (measurable_weightedAux m β r hF).comp (by fun_prop),
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun _ ht =>
      weighted_eq_aux hr F ht x)⟩

theorem measurable_lusin [NeZero n] (m β : ℝ) (q : ℝ≥0∞) {r : ℝ≥0∞} (hr : r ≠ 0)
    {F : ℝ × Space n → ℝ≥0∞} (hF : Measurable F) : Measurable (lusin m β q r F) := by
  have : lusin m β q r F = fun x => nrm q (volume.restrict (Ioi 0))
      fun t => weightedAux m β r F (x, t) := by
    funext x
    exact nrm_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
      fun _ ht => weighted_eq_aux hr F ht x))
  rw [this]
  exact measurable_nrm (F := fun x t => weightedAux m β r F (x, t))
    (measurable_weightedAux m β r hF)

/-! ### Subadditivity -/

/-- The countable triangle inequality for the power `u` of the quasi-norm, for `u ≤ min(p, q, r)`. -/
theorem tentNorm_rpow_le_tsum [NeZero n] {ι : Type*} [Countable ι] {m β u : ℝ} (hu : 0 < u)
    {p q r : ℝ≥0∞} (hup : ENNReal.ofReal u ≤ p) (huq : ENNReal.ofReal u ≤ q)
    (hur : ENNReal.ofReal u ≤ r)
    {F : ℝ × Space n → ℝ≥0∞} {G : ι → ℝ × Space n → ℝ≥0∞} (hG : ∀ i, Measurable (G i))
    (h : ∀ z, F z ^ u ≤ ∑' i, G i z ^ u) :
    tentNorm m β p q r F ^ u ≤ ∑' i, tentNorm m β p q r (G i) ^ u := by
  have hu' : ENNReal.ofReal u ≠ 0 := by simpa using hu
  have hr : r ≠ 0 := fun h => hu' (le_antisymm (h ▸ hur) bot_le)
  refine nrm_rpow_le_tsum hu hup (fun i => (measurable_lusin m β q hr (hG i)).aemeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  refine nrm_rpow_le_tsum hu huq (fun i => aemeasurable_weighted m β hr (hG i) x)
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [weighted]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hu.le]
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact nrm_rpow_le_tsum hu hur (fun i => (hG i).aemeasurable) (Filter.Eventually.of_forall h)

end WhitneyTentSpaces
