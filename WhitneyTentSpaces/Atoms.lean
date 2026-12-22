import WhitneyTentSpaces.Comparison

/-! # Tents, atoms, and the synthesis theorem -/

open MeasureTheory ENNReal Set Filter Topology

namespace WhitneyTentSpaces

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The tent over the ball `B(c, ρ)`: the points `(t, y)` with `B(y, t^{1/m}) ⊆ B(c, ρ)`. -/
def tent (m : ℝ) (c : Space n) (ρ : ℝ) : Set (ℝ × Space n) :=
  {z | 0 < z.1 ∧ Metric.ball z.2 (z.1 ^ m⁻¹) ⊆ Metric.ball c ρ}

/-- The quasi-norm of a vector-valued function in the tent space `T^{p,q,r}_β`. -/
noncomputable def tentNormOf (m β : ℝ) (p q r : ℝ≥0∞) (f : ℝ × Space n → E) : ℝ≥0∞ :=
  tentNorm m β p q r fun z => ‖f z‖ₑ

/-- Membership in the tent space `T^{p,q,r}_β`. -/
def MemTent (m β : ℝ) (p q r : ℝ≥0∞) (f : ℝ × Space n → E) : Prop :=
  AEStronglyMeasurable f (volume.restrict (halfSpace n)) ∧ tentNormOf m β p q r f ≠ ∞

/-- An atom of `T^{p,q,r}_β` with size condition in `L^s`: it is supported in the tent over a ball `B`, and
the norm of its vertical functional in `L^s` is at most `|B|^{1/s - 1/p}`. -/
structure IsAtom (m β p : ℝ) (q r s : ℝ≥0∞) (a : ℝ × Space n → E) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable a (volume.restrict (halfSpace n))
  exists_ball : ∃ (c : Space n) (ρ : ℝ), 0 < ρ ∧
    (∀ᵐ z ∂volume.restrict (halfSpace n), z ∉ tent m c ρ → a z = 0) ∧
    nrm s volume (lusin m β q r fun z => ‖a z‖ₑ) ≤ volume (Metric.ball c ρ) ^ (s.toReal⁻¹ - p⁻¹)

theorem aemeasurable_lusin [NeZero n] (m β : ℝ) (q : ℝ≥0∞) {r : ℝ≥0∞} (hr : r ≠ 0)
    {F : ℝ × Space n → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (halfSpace n))) :
    Measurable (lusin m β q r F) := by
  rw [lusin_congr hF.ae_eq_mk]
  exact measurable_lusin m β q hr hF.measurable_mk

theorem radius_le_of_ball_subset [NeZero n] {y c : Space n} {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ)
    (h : Metric.ball y σ ⊆ Metric.ball c ρ) : σ ≤ ρ := by
  have h1 := measure_mono (μ := volume) h
  rw [volume_ball_eq y hσ, volume_ball_eq c hρ,
    ENNReal.mul_le_mul_iff_left volume_unit_ball_ne_zero volume_unit_ball_ne_top,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact le_of_pow_le_pow_left₀ (NeZero.ne n) hρ h1

theorem dist_lt_of_mem_tent [NeZero n] {m : ℝ} (hm : 0 < m) {c x : Space n} {ρ t : ℝ} (hρ : 0 < ρ)
    {z : ℝ × Space n} (hz : z ∈ tent m c ρ) (hz' : z ∈ whitneyRegion m t x) :
    x ∈ Metric.ball c (3 * ρ) := by
  obtain ⟨h0, hB⟩ := hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz'
  have ht : 0 < t := h0.trans h2
  have h4 := radius_le_of_ball_subset (by positivity) hρ.le hB
  have h5 : t ^ m⁻¹ < 2 * z.1 ^ m⁻¹ := by
    have h6 : t < 2 ^ m * z.1 := by
      rw [Real.rpow_neg zero_le_two, ← div_eq_inv_mul, div_lt_iff₀ (by positivity)] at h1
      linarith
    calc t ^ m⁻¹ < (2 ^ m * z.1) ^ m⁻¹ := Real.rpow_lt_rpow ht.le h6 (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) h0.le, ← Real.rpow_mul zero_le_two,
          mul_inv_cancel₀ hm.ne', Real.rpow_one]
  have h6 : dist z.2 c < ρ := hB (Metric.mem_ball_self (by positivity))
  have h7 : dist z.2 x < t ^ m⁻¹ := h3
  rw [Metric.mem_ball]
  have := dist_triangle_left x c z.2
  linarith

/-- The vertical functional of a function supported in the tent over `B` vanishes outside `3B`. -/
theorem lusin_eq_zero [NeZero n] {m β : ℝ} (hm : 0 < m) {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0)
    {c : Space n} {ρ : ℝ} (hρ : 0 < ρ) {F : ℝ × Space n → ℝ≥0∞}
    (hF : ∀ᵐ z ∂volume.restrict (halfSpace n), z ∉ tent m c ρ → F z = 0) {x : Space n}
    (hx : x ∉ Metric.ball c (3 * ρ)) : lusin m β q r F x = 0 := by
  refine (nrm_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
    fun t ht => ?_))).trans (nrm_zero hq)
  have h1 : whitneyAvg m r F t x = 0 := by
    refine (nrm_congr_ae ?_).trans (nrm_zero hr)
    refine Measure.smul_absolutelyContinuous.ae_le ?_
    have h2 := ae_mono (Measure.restrict_mono_set volume (whitneyRegion_subset (m := m) ht x)) hF
    filter_upwards [h2, ae_restrict_mem (measurableSet_whitneyRegion m t x)] with z hz hz'
    exact hz fun hcon => hx (dist_lt_of_mem_tent hm hρ hcon hz')
  rw [weighted, h1, mul_zero]

theorem volume_triple_ball [NeZero n] (c : Space n) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (Metric.ball c (3 * ρ)) = 3 ^ n * volume (Metric.ball c ρ) := by
  rw [volume_ball_eq c (by positivity), volume_ball_eq c hρ.le, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [ENNReal.ofReal_pow (by norm_num)]; norm_num

section Atom

variable {m β p : ℝ} {q r s : ℝ≥0∞} {a : ℝ × Space n → E}

/-- Hölder's inequality for functions supported in the tent over a ball. -/
theorem nrm_lusin_le [NeZero n] (hm : 0 < m) (hq : q ≠ 0) (hr : r ≠ 0) {s' : ℝ≥0∞} (hs' : s' ≠ 0)
    (hss : s' ≤ s) {c : Space n} {ρ : ℝ} (hρ : 0 < ρ) {F : ℝ × Space n → ℝ≥0∞}
    (hFm : AEMeasurable F (volume.restrict (halfSpace n)))
    (hF : ∀ᵐ z ∂volume.restrict (halfSpace n), z ∉ tent m c ρ → F z = 0) :
    nrm s' volume (lusin m β q r F) ≤ nrm s volume (lusin m β q r F)
      * (3 ^ n * volume (Metric.ball c ρ)) ^ (s'.toReal⁻¹ - s.toReal⁻¹) := by
  rw [← volume_triple_ball c hρ]
  exact nrm_le_nrm_mul hs' hss (aemeasurable_lusin m β q hr hFm).aemeasurable measurableSet_ball
    fun x hx => lusin_eq_zero hm hq hr hρ hF hx

/-- Atoms are uniformly bounded in the tent space. -/
theorem IsAtom.tentNorm_le [NeZero n] (hm : 0 < m) (hp : 0 < p) (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : ENNReal.ofReal p ≤ s) (ha : IsAtom m β p q r s a) :
    tentNormOf m β (ENNReal.ofReal p) q r a ≤ (3 ^ n) ^ (p⁻¹ - s.toReal⁻¹) := by
  obtain ⟨c, ρ, hρ, hsupp, hsize⟩ := ha.exists_ball
  have h0 : volume (Metric.ball c ρ) ≠ 0 := (Metric.measure_ball_pos _ _ hρ).ne'
  have ht : volume (Metric.ball c ρ) ≠ ∞ := measure_ball_lt_top.ne
  have hle : s.toReal⁻¹ ≤ p⁻¹ := by
    by_cases hst : s = ∞
    · simp [hst, hp.le]
    · refine inv_anti₀ hp ?_
      rw [← toReal_ofReal hp.le]; exact toReal_mono hst hs
  have h1 := nrm_lusin_le (β := β) (c := c) hm hq hr (s' := ENNReal.ofReal p) (by simpa using hp) hs hρ
    (F := fun z => ‖a z‖ₑ) ha.aestronglyMeasurable.enorm
    (hsupp.mono fun z hz h => by simp [hz h])
  rw [toReal_ofReal hp.le] at h1
  refine h1.trans ?_
  calc _ ≤ volume (Metric.ball c ρ) ^ (s.toReal⁻¹ - p⁻¹)
        * (3 ^ n * volume (Metric.ball c ρ)) ^ (p⁻¹ - s.toReal⁻¹) := by gcongr
    _ = (3 ^ n) ^ (p⁻¹ - s.toReal⁻¹) * (volume (Metric.ball c ρ) ^ (s.toReal⁻¹ - p⁻¹)
        * volume (Metric.ball c ρ) ^ (p⁻¹ - s.toReal⁻¹)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hle)]; ring
    _ = _ := by rw [← ENNReal.rpow_add _ _ h0 ht]; simp

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

theorem tentNormOf_smul {p' : ℝ≥0∞} (hp : p' ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (c : 𝕜)
    (f : ℝ × Space n → E) :
    tentNormOf m β p' q r (fun z => c • f z) = ‖c‖ₑ * tentNormOf m β p' q r f := by
  unfold tentNormOf
  simp_rw [enorm_smul]
  exact tentNorm_const_mul hp hq hr enorm_ne_top _

/-- A bounded function atom is, up to a factor, an atom with size condition in `L^s`. -/
theorem IsAtom.of_top [NeZero n] (hm : 0 < m) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (ha : IsAtom m β p q r ∞ a) :
    IsAtom m β p q r s fun z => ((((3 : ℝ) ^ n) ^ s.toReal⁻¹ : ℝ) : 𝕜)⁻¹ • a z := by
  obtain ⟨c, ρ, hρ, hsupp, hsize⟩ := ha.exists_ball
  set κ : ℝ := ((3 : ℝ) ^ n) ^ s.toReal⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have h0 : volume (Metric.ball c ρ) ≠ 0 := (Metric.measure_ball_pos _ _ hρ).ne'
  have ht : volume (Metric.ball c ρ) ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨ha.aestronglyMeasurable.const_smul _, c, ρ, hρ,
    hsupp.mono fun z hz h => by rw [hz h, smul_zero], ?_⟩
  have h1 := nrm_lusin_le (β := β) (c := c) hm hq hr hs (s := ∞) le_top hρ (F := fun z => ‖a z‖ₑ)
    ha.aestronglyMeasurable.enorm (hsupp.mono fun z hz h => by simp [hz h])
  have hκe : ‖((κ : ℝ) : 𝕜)⁻¹‖ₑ = ((3 ^ n : ℝ≥0∞) ^ s.toReal⁻¹)⁻¹ := by
    rw [← ofReal_norm, norm_inv, RCLike.norm_ofReal, abs_of_pos hκ0,
      ENNReal.ofReal_inv_of_pos hκ0, hκ, ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have h30 : ((3 : ℝ≥0∞) ^ n) ^ s.toReal⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (by positivity) (by finiteness)).ne'
  have h3t : ((3 : ℝ≥0∞) ^ n) ^ s.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)
  have h2 : (lusin m β q r fun z => ‖((κ : ℝ) : 𝕜)⁻¹ • a z‖ₑ)
      = fun x => ((3 ^ n : ℝ≥0∞) ^ s.toReal⁻¹)⁻¹ * lusin m β q r (fun z => ‖a z‖ₑ) x := by
    funext x
    simp_rw [enorm_smul, hκe]
    exact lusin_const_mul hq hr (ENNReal.inv_ne_top.2 h30) _ x
  rw [h2, nrm_const_mul hs (ENNReal.inv_ne_top.2 h30)]
  simp only [toReal_top, _root_.inv_zero, sub_zero, zero_sub] at h1 hsize
  calc _ ≤ ((3 ^ n : ℝ≥0∞) ^ s.toReal⁻¹)⁻¹ * (volume (Metric.ball c ρ) ^ (-p⁻¹)
        * (3 ^ n * volume (Metric.ball c ρ)) ^ s.toReal⁻¹) := by
        gcongr; exact h1.trans (by gcongr)
    _ = (((3 ^ n : ℝ≥0∞) ^ s.toReal⁻¹)⁻¹ * (3 ^ n) ^ s.toReal⁻¹) *
        (volume (Metric.ball c ρ) ^ s.toReal⁻¹ * volume (Metric.ball c ρ) ^ (-p⁻¹)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel h30 h3t, one_mul, ← ENNReal.rpow_add _ _ h0 ht, sub_eq_add_neg]

theorem isAtom_zero (m β p : ℝ) {q r s : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    IsAtom m β p q r s (fun _ : ℝ × Space n => (0 : E)) := by
  refine ⟨aestronglyMeasurable_const, 0, 1, one_pos, Eventually.of_forall fun _ _ => rfl, ?_⟩
  have : (lusin m β q r fun _ : ℝ × Space n => ‖(0 : E)‖ₑ) = fun _ => 0 := by
    funext x
    have := lusin_const_mul (m := m) (β := β) hq hr zero_ne_top (fun _ : ℝ × Space n => 0) x
    simpa using this
  rw [this, nrm_zero hs]
  exact zero_le

theorem enorm_le_tsum {ι : Type*} {g : ι → E} {y : E} (h : HasSum g y) : ‖y‖ₑ ≤ ∑' i, ‖g i‖ₑ :=
  le_of_tendsto (h.enorm) (Eventually.of_forall fun s =>
    (enorm_sum_le s g).trans (ENNReal.sum_le_tsum s))

/-- **Synthesis.** For `0 < p ≤ min(1, q, r)` a series of atoms with coefficients in `ℓ^p` which
converges almost everywhere has a sum in the tent space. -/
theorem synthesis [NeZero n] {ι : Type*} [Countable ι] (hm : 0 < m) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpq : ENNReal.ofReal p ≤ q) (hpr : ENNReal.ofReal p ≤ r) (hs : ENNReal.ofReal p ≤ s)
    {l : ι → 𝕜} {a : ι → ℝ × Space n → E} (ha : ∀ i, IsAtom m β p q r s (a i))
    {f : ℝ × Space n → E}
    (hf : ∀ᵐ z ∂volume.restrict (halfSpace n), HasSum (fun i => l i • a i z) (f z)) :
    tentNormOf m β (ENNReal.ofReal p) q r f
      ≤ (3 ^ n) ^ (p⁻¹ - s.toReal⁻¹) * (∑' i, ‖l i‖ₑ ^ p) ^ p⁻¹ := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hq : q ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpq) bot_le)
  have hr : r ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpr) bot_le)
  set c : ℝ≥0∞ := (3 ^ n) ^ (p⁻¹ - s.toReal⁻¹) with hc
  have hmeas : ∀ i, AEMeasurable (fun z => ‖l i • a i z‖ₑ) (volume.restrict (halfSpace n)) :=
    fun i => ((ha i).aestronglyMeasurable.const_smul (l i)).enorm
  have h1 : tentNormOf m β (ENNReal.ofReal p) q r f
      ≤ tentNorm m β (ENNReal.ofReal p) q r fun z => ∑' i, (hmeas i).mk _ z := by
    have h2 : ∀ᵐ z ∂volume.restrict (halfSpace n), ‖f z‖ₑ ≤ ∑' i, (hmeas i).mk _ z := by
      filter_upwards [hf, ae_all_iff.2 fun i => (hmeas i).ae_eq_mk] with z hz hz'
      refine (enorm_le_tsum hz).trans (le_of_eq (tsum_congr hz'))
    unfold tentNormOf
    rw [tentNorm_congr (G := fun z => min ‖f z‖ₑ (∑' i, (hmeas i).mk _ z))
      (h2.mono fun z hz => (min_eq_left hz).symm)]
    exact tentNorm_mono fun z => min_le_right _ _
  have h3 := tentNorm_rpow_le_tsum (m := m) (β := β) hp le_rfl hpq hpr
    (F := fun z => ∑' i, (hmeas i).mk _ z) (fun i => (hmeas i).measurable_mk)
    (fun z => tsum_rpow_le hp hp1 _)
  refine h1.trans ?_
  rw [← ENNReal.rpow_le_rpow_iff hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul _ p⁻¹,
    inv_mul_cancel₀ hp.ne', rpow_one, ← ENNReal.tsum_mul_left]
  refine h3.trans (ENNReal.tsum_le_tsum fun i => ?_)
  rw [← tentNorm_congr (hmeas i).ae_eq_mk, mul_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  refine ENNReal.rpow_le_rpow ?_ hp.le
  refine (tentNormOf_smul hp' hq hr (l i) (a i)).le.trans ?_
  gcongr
  exact (ha i).tentNorm_le hm hp hq hr hs

/-- The sum of a series of atoms belongs to the tent space. -/
theorem synthesis_memTent [NeZero n] {ι : Type*} [Countable ι] (hm : 0 < m) (hp : 0 < p)
    (hp1 : p ≤ 1) (hpq : ENNReal.ofReal p ≤ q) (hpr : ENNReal.ofReal p ≤ r)
    (hs : ENNReal.ofReal p ≤ s) {l : ι → 𝕜} (hl : ∑' i, ‖l i‖ₑ ^ p ≠ ∞)
    {a : ι → ℝ × Space n → E} (ha : ∀ i, IsAtom m β p q r s (a i)) {f : ℝ × Space n → E}
    (hf : ∀ᵐ z ∂volume.restrict (halfSpace n), HasSum (fun i => l i • a i z) (f z)) :
    MemTent m β (ENNReal.ofReal p) q r f := by
  have hle : s.toReal⁻¹ ≤ p⁻¹ := by
    by_cases hst : s = ∞
    · simp [hst, hp.le]
    · refine inv_anti₀ hp ?_
      rw [← toReal_ofReal hp.le]; exact toReal_mono hst hs
  refine ⟨?_, ne_top_of_le_ne_top ?_ (synthesis hm hp hp1 hpq hpr hs ha hf)⟩
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun S z => ∑ i ∈ S, l i • a i z) (fun S => ?_) hf
    exact Finset.aestronglyMeasurable_fun_sum S fun i _ =>
      (ha i).aestronglyMeasurable.const_smul (l i)
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hle) (by finiteness))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hl)

/-- The partial sums of a series of atoms converge in the quasi-norm of the tent space. -/
theorem synthesis_tendsto [NeZero n] {ι : Type*} [Countable ι] (hm : 0 < m) (hp : 0 < p)
    (hp1 : p ≤ 1) (hpq : ENNReal.ofReal p ≤ q) (hpr : ENNReal.ofReal p ≤ r)
    (hs : ENNReal.ofReal p ≤ s) {l : ι → 𝕜} (hl : ∑' i, ‖l i‖ₑ ^ p ≠ ∞)
    {a : ι → ℝ × Space n → E} (ha : ∀ i, IsAtom m β p q r s (a i)) {f : ℝ × Space n → E}
    (hf : ∀ᵐ z ∂volume.restrict (halfSpace n), HasSum (fun i => l i • a i z) (f z)) :
    Tendsto (fun S : Finset ι => tentNormOf m β (ENNReal.ofReal p) q r
      fun z => f z - ∑ i ∈ S, l i • a i z) atTop (𝓝 0) := by
  classical
  have hle : s.toReal⁻¹ ≤ p⁻¹ := by
    by_cases hst : s = ∞
    · simp [hst, hp.le]
    · refine inv_anti₀ hp ?_
      rw [← toReal_ofReal hp.le]; exact toReal_mono hst hs
  have hct : ((3 : ℝ≥0∞) ^ n) ^ (p⁻¹ - s.toReal⁻¹) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hle) (by finiteness)
  have hbound : ∀ S : Finset ι, tentNormOf m β (ENNReal.ofReal p) q r
      (fun z => f z - ∑ i ∈ S, l i • a i z)
      ≤ (3 ^ n) ^ (p⁻¹ - s.toReal⁻¹) * (∑' i : {i // i ∉ S}, ‖l i‖ₑ ^ p) ^ p⁻¹ := by
    intro S
    have h1 : ∀ᵐ z ∂volume.restrict (halfSpace n),
        HasSum (fun i : {i // i ∉ S} => l i • a i z) (f z - ∑ i ∈ S, l i • a i z) := by
      filter_upwards [hf] with z hz
      exact (Finset.hasSum_compl_iff (f := fun i => l i • a i z) S).2 (by simpa using hz)
    exact synthesis (l := fun i : {i // i ∉ S} => l i) (a := fun i : {i // i ∉ S} => a i)
      hm hp hp1 hpq hpr hs (fun i => ha i) h1
  have h2 := ENNReal.tendsto_tsum_compl_atTop_zero hl
  have h3 : Tendsto (fun S : Finset ι => ((3 : ℝ≥0∞) ^ n) ^ (p⁻¹ - s.toReal⁻¹)
      * (∑' i : {i // i ∉ S}, ‖l i‖ₑ ^ p) ^ p⁻¹) atTop (𝓝 0) := by
    have h4 := (ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0 |>.comp h2
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h4
    simpa using ENNReal.Tendsto.const_mul h4 (Or.inr hct)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) hbound

end Atom

end WhitneyTentSpaces
