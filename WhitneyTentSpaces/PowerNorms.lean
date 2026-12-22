import Mathlib

/-! # Power norms of nonnegative functions

For a function `F` with values in `[0,∞]` and an exponent `0 < q ≤ ∞` the quantity `nrm q μ F` is the
usual quasi-norm of `L^q(μ)`; it is the essential supremum if `q = ∞`. -/

open MeasureTheory ENNReal Set

namespace WhitneyTentSpaces

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The quasi-norm `(∫ F^q dμ)^{1/q}`, and the essential supremum for `q = ∞`. -/
noncomputable def nrm (q : ℝ≥0∞) (μ : Measure α) (F : α → ℝ≥0∞) : ℝ≥0∞ :=
  if q = ∞ then essSup F μ else (∫⁻ a, F a ^ q.toReal ∂μ) ^ q.toReal⁻¹

theorem nrm_top (F : α → ℝ≥0∞) : nrm ∞ μ F = essSup F μ := by simp [nrm]

theorem nrm_of_ne_top {q : ℝ≥0∞} (hq : q ≠ ∞) (F : α → ℝ≥0∞) :
    nrm q μ F = (∫⁻ a, F a ^ q.toReal ∂μ) ^ q.toReal⁻¹ := by simp [nrm, hq]

theorem nrm_rpow {q : ℝ≥0∞} (h0 : q ≠ 0) (hq : q ≠ ∞) (F : α → ℝ≥0∞) :
    nrm q μ F ^ q.toReal = ∫⁻ a, F a ^ q.toReal ∂μ := by
  rw [nrm_of_ne_top hq, ← ENNReal.rpow_mul, inv_mul_cancel₀ (toReal_pos h0 hq).ne', rpow_one]

theorem nrm_eq_eLpNorm {q : ℝ≥0∞} (h0 : q ≠ 0) {F : α → ℝ≥0∞} (hF : AEMeasurable F μ) :
    nrm q μ F = eLpNorm F q μ := by
  by_cases hq : q = ∞
  · subst hq
    rw [nrm_top, eLpNorm_exponent_top hF.aestronglyMeasurable]; simp [eLpNormEssSup]
  · rw [nrm_of_ne_top hq, eLpNorm_eq_eLpNorm' h0 hq hF.aestronglyMeasurable]; simp [eLpNorm']

theorem nrm_mono_ae {q : ℝ≥0∞} {F G : α → ℝ≥0∞} (h : ∀ᵐ a ∂μ, F a ≤ G a) :
    nrm q μ F ≤ nrm q μ G := by
  by_cases hq : q = ∞
  · subst hq; simpa only [nrm_top] using essSup_mono_ae h
  · rw [nrm_of_ne_top hq, nrm_of_ne_top hq]
    have := lintegral_mono_ae (μ := μ) (f := fun a => F a ^ q.toReal)
      (g := fun a => G a ^ q.toReal) (h.mono fun a ha => by gcongr)
    gcongr

theorem nrm_mono {q : ℝ≥0∞} {F G : α → ℝ≥0∞} (h : ∀ a, F a ≤ G a) : nrm q μ F ≤ nrm q μ G :=
  nrm_mono_ae (Filter.Eventually.of_forall h)

theorem nrm_congr_ae {q : ℝ≥0∞} {F G : α → ℝ≥0∞} (h : ∀ᵐ a ∂μ, F a = G a) :
    nrm q μ F = nrm q μ G :=
  le_antisymm (nrm_mono_ae (h.mono fun _ h => h.le)) (nrm_mono_ae (h.mono fun _ h => h.ge))

theorem nrm_zero {q : ℝ≥0∞} (h0 : q ≠ 0) : nrm q μ (fun _ => 0) = 0 := by
  rw [nrm_eq_eLpNorm h0 aemeasurable_const]; exact eLpNorm_zero

theorem nrm_const_mul {q : ℝ≥0∞} (h0 : q ≠ 0) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : α → ℝ≥0∞) :
    nrm q μ (fun a => c * F a) = c * nrm q μ F := by
  by_cases hq : q = ∞
  · subst hq; simp only [nrm_top]; exact ENNReal.essSup_const_mul
  · have hp := toReal_pos h0 hq
    rw [nrm_of_ne_top hq, nrm_of_ne_top hq]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [lintegral_const_mul' _ _ (rpow_ne_top_of_nonneg hp.le hc),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp.ne', rpow_one]

/-- The quasi-norms with exponents `q` and `q/p`. -/
theorem nrm_rpow_div {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (h0 : q ≠ 0) (F : α → ℝ≥0∞) :
    nrm q μ F ^ p = nrm (q / ENNReal.ofReal p) μ (fun a => F a ^ p) := by
  by_cases hq : q = ∞
  · subst hq
    rw [ENNReal.top_div_of_ne_top ofReal_ne_top, nrm_top, nrm_top]
    let iso := (ENNReal.strictMono_rpow_of_pos hp).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hp.ne').2
    exact iso.essSup_apply F μ
  · have h1 : q / ENNReal.ofReal p ≠ ∞ :=
      ENNReal.div_ne_top hq (by simpa using hp)
    rw [nrm_of_ne_top hq, nrm_of_ne_top h1, toReal_div, toReal_ofReal hp.le, ← ENNReal.rpow_mul]
    congr 1
    · refine lintegral_congr fun a => ?_
      rw [← ENNReal.rpow_mul]; congr 1; field_simp
    · rw [inv_div]; ring

theorem nrm_tsum_le {ι : Type*} [Countable ι] {q : ℝ≥0∞} (hq1 : 1 ≤ q) {G : ι → α → ℝ≥0∞}
    (hG : ∀ i, AEMeasurable (G i) μ) :
    nrm q μ (fun a => ∑' i, G i a) ≤ ∑' i, nrm q μ (G i) := by
  classical
  have h0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  by_cases hq : q = ∞
  · subst hq
    simp only [nrm_top]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_all_iff.2 fun i => ENNReal.ae_le_essSup (μ := μ) (G i)] with a ha
    exact ENNReal.tsum_le_tsum ha
  · have hp := toReal_pos h0 hq
    have hfin : ∀ s : Finset ι, nrm q μ (fun a => ∑ i ∈ s, G i a) ≤ ∑' i, nrm q μ (G i) := by
      intro s
      have hs : AEMeasurable (fun a => ∑ i ∈ s, G i a) μ := s.aemeasurable_fun_sum fun i _ => hG i
      rw [nrm_eq_eLpNorm h0 hs]
      have := eLpNorm_sum_le (μ := μ) (f := G) (s := s) hq1
      rw [show (∑ i ∈ s, G i) = fun a => ∑ i ∈ s, G i a from by ext; simp] at this
      refine this.trans (le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum s))
      exact Finset.sum_congr rfl fun i _ => (nrm_eq_eLpNorm h0 (hG i)).symm
    rw [nrm_of_ne_top hq, ENNReal.rpow_inv_le_iff hp]
    have hsup : ∀ a, (∑' i, G i a) ^ q.toReal = ⨆ s : Finset ι, (∑ i ∈ s, G i a) ^ q.toReal := by
      intro a
      rw [ENNReal.tsum_eq_iSup_sum]
      exact (ENNReal.orderIsoRpow q.toReal hp).map_iSup _
    simp_rw [hsup]
    rw [lintegral_iSup_directed
      (fun s => (s.aemeasurable_fun_sum fun i _ => hG i).pow_const _)]
    · refine iSup_le fun s => ?_
      rw [← nrm_rpow h0 hq]
      gcongr
      exact hfin s
    · refine directed_of_isDirected_le fun s t hst a => ?_
      dsimp only
      gcongr

/-- The basic subadditivity: if `0 < p ≤ q` and `H^p ≤ ∑ G_i^p` pointwise, the same holds for the
quasi-norms of `L^q`. -/
theorem nrm_rpow_le_tsum {ι : Type*} [Countable ι] {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞}
    (hpq : ENNReal.ofReal p ≤ q) {H : α → ℝ≥0∞} {G : ι → α → ℝ≥0∞}
    (hG : ∀ i, AEMeasurable (G i) μ) (h : ∀ᵐ a ∂μ, H a ^ p ≤ ∑' i, G i a ^ p) :
    nrm q μ H ^ p ≤ ∑' i, nrm q μ (G i) ^ p := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have h0 : q ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpq) bot_le)
  simp_rw [nrm_rpow_div hp h0]
  refine (nrm_mono_ae h).trans (nrm_tsum_le ?_ fun i => (hG i).pow_const _)
  rwa [ENNReal.le_div_iff_mul_le (Or.inl hp') (Or.inl ofReal_ne_top), one_mul]

theorem tsum_rpow_le {ι : Type*} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (a : ι → ℝ≥0∞) :
    (∑' i, a i) ^ p ≤ ∑' i, a i ^ p := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  rw [show (⨆ s : Finset ι, ∑ i ∈ s, a i) ^ p = ⨆ s : Finset ι, (∑ i ∈ s, a i) ^ p from
    (ENNReal.orderIsoRpow p hp).map_iSup _]
  refine iSup_le fun s => le_trans ?_ (ENNReal.sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty => simp [hp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (by gcongr)

/-- Hölder's inequality for a function which vanishes outside `S`. -/
theorem nrm_le_nrm_mul {p q : ℝ≥0∞} (h0 : p ≠ 0) (hpq : p ≤ q) {F : α → ℝ≥0∞}
    (hF : AEMeasurable F μ) {S : Set α} (hS : MeasurableSet S) (h : ∀ a, a ∉ S → F a = 0) :
    nrm p μ F ≤ nrm q μ F * μ S ^ (p.toReal⁻¹ - q.toReal⁻¹) := by
  have hq0 : q ≠ 0 := fun h => h0 (le_antisymm (h ▸ hpq) bot_le)
  have hind : S.indicator F = F := by
    ext a; by_cases ha : a ∈ S <;> simp [ha, h]
  have key : ∀ s : ℝ≥0∞, s ≠ 0 → nrm s μ F = eLpNorm F s (μ.restrict S) := by
    intro s hs
    rw [nrm_eq_eLpNorm hs hF, ← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, hind]
  rw [key p h0, key q hq0]
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict S) hpq
    hF.restrict.aestronglyMeasurable
  simpa using this

theorem nrm_restrict {q : ℝ≥0∞} (h0 : q ≠ 0) {S : Set α} (hS : MeasurableSet S) (F : α → ℝ≥0∞) :
    nrm q (μ.restrict S) F = nrm q μ (S.indicator F) := by
  by_cases hq : q = ∞
  · subst hq
    simp only [nrm_top]
    exact (ENNReal.essSup_indicator_eq_essSup_restrict hS.nullMeasurableSet).symm
  · have hp := toReal_pos h0 hq
    rw [nrm_of_ne_top hq, nrm_of_ne_top hq, ← lintegral_indicator hS]
    congr 1
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ S <;> simp [ha, hp]

theorem nrm_mono_measure {q : ℝ≥0∞} {ν : Measure α} (h : μ ≤ ν) (F : α → ℝ≥0∞) :
    nrm q μ F ≤ nrm q ν F := by
  by_cases hq : q = ∞
  · subst hq
    simpa only [nrm_top] using essSup_mono_measure (Measure.absolutelyContinuous_of_le h)
  · rw [nrm_of_ne_top hq, nrm_of_ne_top hq]
    have := lintegral_mono' h (le_refl fun a => F a ^ q.toReal)
    gcongr

/-- A lower bound on a set gives a lower bound for the quasi-norm. -/
theorem le_nrm_of_le {q : ℝ≥0∞} (h0 : q ≠ 0) {S : Set α} (hS : MeasurableSet S) (hμ : μ S ≠ 0)
    {c : ℝ≥0∞} {F : α → ℝ≥0∞} (h : ∀ a ∈ S, c ≤ F a) :
    c * μ S ^ q.toReal⁻¹ ≤ nrm q (μ.restrict S) F := by
  have h1 : nrm q (μ.restrict S) (fun _ => c) ≤ nrm q (μ.restrict S) F :=
    nrm_mono_ae ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall h))
  refine le_trans (le_of_eq ?_) h1
  rw [nrm_eq_eLpNorm h0 aemeasurable_const, eLpNorm_const _ h0 (by simpa using hμ)]
  simp

/-- An upper bound on a set gives an upper bound for the quasi-norm. -/
theorem nrm_le_of_le {q : ℝ≥0∞} (h0 : q ≠ 0) {S : Set α} (hS : MeasurableSet S)
    {c : ℝ≥0∞} {F : α → ℝ≥0∞} (h : ∀ a ∈ S, F a ≤ c) (h' : ∀ a, a ∉ S → F a = 0) :
    nrm q μ F ≤ c * μ S ^ q.toReal⁻¹ := by
  by_cases hq : q = ∞
  · subst hq
    simp only [nrm_top, toReal_top, _root_.inv_zero, rpow_zero, mul_one]
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ S
    · simpa using h a ha
    · simp [h' a ha]
  · have hp := toReal_pos h0 hq
    rw [nrm_of_ne_top hq]
    have : ∫⁻ a, F a ^ q.toReal ∂μ ≤ c ^ q.toReal * μ S := by
      rw [← lintegral_indicator_const hS]
      refine lintegral_mono fun a => ?_
      by_cases ha : a ∈ S
      · simp only [ha, indicator_of_mem]; have := h a ha; gcongr
      · simp [ha, h' a ha, hp]
    refine (ENNReal.rpow_le_rpow this (inv_nonneg.2 hp.le)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp.ne', rpow_one]

/-- If a measure is dominated by finitely many measures, then one of these carries a comparable
quasi-norm. -/
theorem exists_nrm_le {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ≥0∞} (h0 : r ≠ 0) {c : ℝ≥0∞}
    (hc : c ≠ 0) {ν : ι → Measure α} (h : μ ≤ c • Measure.sum ν) (F : α → ℝ≥0∞) :
    ∃ i, nrm r μ F ≤ (c * Fintype.card ι) ^ r.toReal⁻¹ * nrm r (ν i) F := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => nrm r (ν i) F
  refine ⟨i, (nrm_mono_measure h F).trans ?_⟩
  by_cases hr : r = ∞
  · subst hr
    simp only [toReal_top, _root_.inv_zero, rpow_zero, one_mul, nrm_top] at hi ⊢
    refine (essSup_mono_measure (Measure.smul_absolutelyContinuous)).trans ?_
    refine essSup_le_of_ae_le _ ?_
    rw [Filter.EventuallyLE, Measure.ae_sum_iff]
    exact fun j => (ENNReal.ae_le_essSup (μ := ν j) F).mono fun a ha => ha.trans (hi j)
  · have hp := toReal_pos h0 hr
    rw [nrm_of_ne_top hr, ENNReal.rpow_inv_le_iff hp,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', rpow_one,
      lintegral_smul_measure, lintegral_sum_measure, tsum_fintype, mul_assoc, smul_eq_mul]
    gcongr
    calc ∑ j, ∫⁻ a, F a ^ r.toReal ∂ν j ≤ ∑ _j : ι, nrm r (ν i) F ^ r.toReal := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← nrm_rpow h0 hr]; exact ENNReal.rpow_le_rpow (hi j) hp.le
      _ = _ := by simp

theorem measurable_nrm {β : Type*} [MeasurableSpace β] [SFinite μ] {q : ℝ≥0∞}
    {F : β → α → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable fun b => nrm q μ (F b) := by
  by_cases hq : q = ∞
  · subst hq
    simp only [nrm_top]
    refine measurable_of_Iic fun c => ?_
    have : (fun b => essSup (F b) μ) ⁻¹' Iic c
        = (fun b => μ (Prod.mk b ⁻¹' {x : β × α | c < Function.uncurry F x})) ⁻¹' {0} := by
      ext b
      simp only [mem_preimage, mem_Iic, mem_singleton_iff]
      constructor
      · intro h
        have := (ENNReal.ae_le_essSup (μ := μ) (F b)).mono fun a ha => ha.trans h
        rw [ae_iff] at this
        simpa [Function.uncurry] using this
      · intro h
        refine essSup_le_of_ae_le _ ?_
        rw [Filter.EventuallyLE, ae_iff]
        simpa [Function.uncurry] using h
    rw [this]
    exact measurable_measure_prodMk_left (measurableSet_lt measurable_const hF)
      (measurableSet_singleton 0)
  · simp only [nrm_of_ne_top hq]
    exact (Measurable.lintegral_prod_right' (f := fun x : β × α => Function.uncurry F x ^ q.toReal)
      (hF.pow_const _)).pow_const _

section Count

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem nrm_count {q : ℝ≥0∞} (hq : q ≠ ∞) (a : ι → ℝ≥0∞) :
    nrm q Measure.count a = (∑' i, a i ^ q.toReal) ^ q.toReal⁻¹ := by
  rw [nrm_of_ne_top hq, lintegral_count]

theorem nrm_count_top (a : ι → ℝ≥0∞) : nrm ∞ Measure.count a = ⨆ i, a i := by
  rw [nrm_top]; exact essSup_count a

theorem le_nrm_count {q : ℝ≥0∞} (h0 : q ≠ 0) (a : ι → ℝ≥0∞) (i : ι) :
    a i ≤ nrm q Measure.count a := by
  by_cases hq : q = ∞
  · subst hq; rw [nrm_count_top]; exact le_iSup a i
  · have hp := toReal_pos h0 hq
    rw [nrm_count hq, ENNReal.le_rpow_inv_iff hp]
    exact ENNReal.le_tsum (f := fun i => a i ^ q.toReal) i

/-- The quasi-norm of a sequence is determined by its finite subfamilies. -/
theorem nrm_count_le {q : ℝ≥0∞} (h0 : q ≠ 0) {a : ι → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ s : Finset ι, s.Nonempty →
      nrm q Measure.count ((s : Set ι).indicator a) ≤ c) :
    nrm q Measure.count a ≤ c := by
  classical
  by_cases hq : q = ∞
  · subst hq
    rw [nrm_count_top]
    refine iSup_le fun i => le_trans ?_ (h {i} (by simp))
    refine le_trans (le_of_eq ?_) (le_nrm_count h0 _ i)
    simp
  · have hp := toReal_pos h0 hq
    rw [nrm_count hq, ENNReal.rpow_inv_le_iff hp, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have := h s hs
    rw [nrm_count hq, ENNReal.rpow_inv_le_iff hp] at this
    refine le_trans (le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum s)) this
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]

end Count

end WhitneyTentSpaces
