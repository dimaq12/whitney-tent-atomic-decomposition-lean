import WhitneyTentSpaces.Decomposition

/-! # Extrapolation from atoms

An operator which is bounded on `T^{q,q,r}_β` and uniformly bounded on atoms is bounded on
`T^{p,q,r}_β`. The boundedness on `T^{q,q,r}_β` is used for the convergence of the atomic series. -/

open MeasureTheory ENNReal Set Filter Topology

namespace WhitneyTentSpaces

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- The triangle inequality for the power `u` of the quasi-norm. -/
theorem tentNormOf_add_rpow_le [NeZero n] {m β u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {p q r : ℝ≥0∞}
    (hup : ENNReal.ofReal u ≤ p) (huq : ENNReal.ofReal u ≤ q) (hur : ENNReal.ofReal u ≤ r)
    {f g : ℝ × Space n → E} (hf : AEStronglyMeasurable f (volume.restrict (halfSpace n)))
    (hg : AEStronglyMeasurable g (volume.restrict (halfSpace n))) :
    tentNormOf m β p q r (fun z => f z + g z) ^ u
      ≤ tentNormOf m β p q r f ^ u + tentNormOf m β p q r g ^ u := by
  have hf' := hf.enorm
  have hg' := hg.enorm
  set G : Bool → ℝ × Space n → ℝ≥0∞ := fun b => if b then hf'.mk _ else hg'.mk _ with hG
  have h1 : tentNormOf m β p q r (fun z => f z + g z)
      ≤ tentNorm m β p q r fun z => hf'.mk _ z + hg'.mk _ z := by
    have h2 : ∀ᵐ z ∂volume.restrict (halfSpace n), ‖f z + g z‖ₑ ≤ hf'.mk _ z + hg'.mk _ z := by
      filter_upwards [hf'.ae_eq_mk, hg'.ae_eq_mk] with z h3 h4
      rw [← h3, ← h4]; exact enorm_add_le _ _
    unfold tentNormOf
    rw [tentNorm_congr (G := fun z => min ‖f z + g z‖ₑ (hf'.mk _ z + hg'.mk _ z))
      (h2.mono fun z hz => (min_eq_left hz).symm)]
    exact tentNorm_mono fun z => min_le_right _ _
  have h5 := tentNorm_rpow_le_tsum (m := m) (β := β) hu hup huq hur
    (F := fun z => hf'.mk _ z + hg'.mk _ z) (G := G)
    (fun b => by cases b <;> simp only [hG] <;> [exact hg'.measurable_mk; exact hf'.measurable_mk])
    (fun z => by
      rw [tsum_bool, add_comm (G false z ^ u)]
      exact ENNReal.rpow_add_le_add_rpow _ _ hu.le hu1)
  rw [tsum_bool, add_comm (tentNorm m β p q r (G false) ^ u)] at h5
  refine (ENNReal.rpow_le_rpow h1 hu.le).trans (h5.trans (le_of_eq ?_))
  congr 2
  · exact (tentNorm_congr hf'.ae_eq_mk).symm
  · exact (tentNorm_congr hg'.ae_eq_mk).symm

theorem MemTent.add [NeZero n] {m β : ℝ} {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {f g : ℝ × Space n → E} (hf : MemTent m β p q r f) (hg : MemTent m β p q r g) :
    MemTent m β p q r fun z => f z + g z := by
  set w : ℝ≥0∞ := min 1 (min p (min q r)) with hw
  have hw0 : 0 < w := by simp [hw, pos_iff_ne_zero, hp, hq, hr]
  have hw1 : w ≤ 1 := min_le_left _ _
  have hwt : w ≠ ∞ := ne_top_of_le_ne_top one_ne_top hw1
  have hu : 0 < w.toReal := toReal_pos hw0.ne' hwt
  have hu1 : w.toReal ≤ 1 := by simpa using toReal_mono one_ne_top hw1
  have he : ENNReal.ofReal w.toReal = w := ofReal_toReal hwt
  have h2 : w ≤ min p (min q r) := min_le_right _ _
  have h := tentNormOf_add_rpow_le (m := m) (β := β) hu hu1 (he.le.trans (h2.trans (min_le_left _ _)))
    (he.le.trans (h2.trans ((min_le_right _ _).trans (min_le_left _ _))))
    (he.le.trans (h2.trans ((min_le_right _ _).trans (min_le_right _ _)))) hf.1 hg.1
  refine ⟨hf.1.add hg.1, fun ht => ?_⟩
  rw [ht, ENNReal.top_rpow_of_pos hu, top_le_iff] at h
  exact ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hu.le hf.2,
    ENNReal.rpow_ne_top_of_nonneg hu.le hg.2⟩ h

theorem memTent_zero (m β : ℝ) {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    MemTent m β p q r fun _ : ℝ × Space n => (0 : E) := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  have := tentNorm_const_mul (m := m) (β := β) hp hq hr zero_ne_top (fun _ : ℝ × Space n => 0)
  simp only [zero_mul] at this
  simp [tentNormOf, this]

theorem MemTent.smul {m β : ℝ} {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (c : 𝕜)
    {f : ℝ × Space n → E} (hf : MemTent m β p q r f) : MemTent m β p q r fun z => c • f z :=
  ⟨hf.1.const_smul c, by
    rw [tentNormOf_smul hp hq hr]; exact ENNReal.mul_ne_top enorm_ne_top hf.2⟩

theorem MemTent.sub [NeZero n] {m β : ℝ} {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {f g : ℝ × Space n → E} (hf : MemTent m β p q r f) (hg : MemTent m β p q r g) :
    MemTent m β p q r fun z => f z - g z := by
  have hg' : MemTent m β p q r fun z => -g z := by
    refine ⟨hg.1.neg, ?_⟩
    unfold tentNormOf
    simp_rw [enorm_neg]
    exact hg.2
  simpa [sub_eq_add_neg] using hf.add hp hq hr hg'

theorem memTent_sum [NeZero n] {m β : ℝ} {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {ι : Type*} (S : Finset ι) {g : ι → ℝ × Space n → E} (hg : ∀ i ∈ S, MemTent m β p q r (g i)) :
    MemTent m β p q r fun z => ∑ i ∈ S, g i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using memTent_zero m β hp hq hr
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i S)).add hp hq hr
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- Atoms with the size condition in `L^s` belong to `T^{p',q,r}_β` for all finite `p' ≤ s`. -/
theorem IsAtom.memTent [NeZero n] {m β p : ℝ} (hm : 0 < m) {p' q r s : ℝ≥0∞} (hp' : p' ≠ 0)
    (hpt : p' ≠ ∞) (hps : p' ≤ s) (hq : q ≠ 0) (hr : r ≠ 0) {a : ℝ × Space n → E}
    (ha : IsAtom m β p q r s a) : MemTent m β p' q r a := by
  refine ⟨ha.aestronglyMeasurable, ?_⟩
  obtain ⟨c, ρ, hρ, hsupp, hsize⟩ := ha.exists_ball
  have h0 : volume (Metric.ball c ρ) ≠ 0 := (Metric.measure_ball_pos _ _ hρ).ne'
  have ht : volume (Metric.ball c ρ) ≠ ∞ := measure_ball_lt_top.ne
  have h1 := nrm_lusin_le (β := β) (c := c) hm hq hr hp' hps hρ (F := fun z => ‖a z‖ₑ)
    ha.aestronglyMeasurable.enorm (hsupp.mono fun z hz h => by simp [hz h])
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ?_ hsize) ?_) h1
  · simp [ENNReal.rpow_eq_top_iff, h0, ht]
  · have h2 : (3 : ℝ≥0∞) ^ n * volume (Metric.ball c ρ) ≠ 0 := mul_ne_zero (by positivity) h0
    have h3 : (3 : ℝ≥0∞) ^ n * volume (Metric.ball c ρ) ≠ ∞ :=
      ENNReal.mul_ne_top (by finiteness) ht
    simp [ENNReal.rpow_eq_top_iff, h2, h3]

/-- **Extrapolation, sublinear form.** Let `0 < p ≤ q < ∞`. If `Φ` is `p`-subadditive, homogeneous and
bounded on `T^{q,q,r}_β`, with some constant `K`, and `Φ ≤ M` on atoms, then `Φ` is bounded by a multiple of
`M` times the quasi-norm of `T^{p,q,r}_β` on the intersection of the two spaces. The factor does not depend
on `K`. -/
theorem extrapolation_from_atoms [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    {q r : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hqt : q ≠ ∞) (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (Φ : (ℝ × Space n → E) → ℝ≥0∞) (K M : ℝ≥0∞), K ≠ ∞ →
      (∀ f g, MemTent m β q q r f → MemTent m β q q r g →
        Φ (fun z => f z + g z) ^ p ≤ Φ f ^ p + Φ g ^ p) →
      (∀ (c : 𝕜) f, MemTent m β q q r f → Φ (fun z => c • f z) ≤ ‖c‖ₑ * Φ f) →
      (∀ f, MemTent m β q q r f → Φ f ≤ K * tentNormOf m β q q r f) →
      (∀ a, IsAtom m β p q r ∞ a → Φ a ≤ M) →
      ∀ f, MemTent m β (ENNReal.ofReal p) q r f → MemTent m β q q r f →
        Φ f ≤ C * M * tentNormOf m β (ENNReal.ofReal p) q r f := by
  classical
  have hq : q ≠ 0 := fun h => (by simpa using hp : ENNReal.ofReal p ≠ 0)
    (le_antisymm (h ▸ hpq) bot_le)
  obtain ⟨C, hC, h⟩ := atomic_decomposition (n := n) (E := E) (𝕜 := 𝕜) hm β hp hpq hr
  refine ⟨C, hC, fun Φ K M hK hadd hsmul hbd hat f hf hfq => ?_⟩
  obtain ⟨l, a, ha, -, -, hl, hlim⟩ := h f hf
  have hlim := hlim hqt hfq.2
  have hamem : ∀ i, MemTent m β q q r (a i) := fun i => (ha i).memTent hm hq hqt le_top hq hr
  have hsum : ∀ S : Finset (ℤ × Cube n), MemTent m β q q r (fun z => ∑ i ∈ S, l i • a i z) ∧
      Φ (fun z => ∑ i ∈ S, l i • a i z) ^ p ≤ ∑ i ∈ S, (‖l i‖ₑ * M) ^ p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using memTent_zero m β hq hq hr, ?_⟩
      have h1 := hsmul 0 _ (memTent_zero (E := E) (n := n) m β hq hq hr)
      simp only [smul_zero, enorm_zero, zero_mul] at h1
      simp [le_antisymm h1 bot_le, hp]
    | insert i S hi ih =>
      have h1 := (hamem i).smul hq hq hr (l i)
      simp only [Finset.sum_insert hi]
      refine ⟨h1.add hq hq hr ih.1, (hadd _ _ h1 ih.1).trans (add_le_add ?_ ih.2)⟩
      exact ENNReal.rpow_le_rpow ((hsmul _ _ (hamem i)).trans (by gcongr; exact hat _ (ha i))) hp.le
  have hbound : ∀ S : Finset (ℤ × Cube n), Φ f ^ p
      ≤ (K * tentNormOf m β q q r fun z => f z - ∑ i ∈ S, l i • a i z) ^ p
        + M ^ p * ∑' i, ‖l i‖ₑ ^ p := by
    intro S
    have h1 := hfq.sub hq hq hr (hsum S).1
    have h2 := hadd _ _ h1 (hsum S).1
    simp only [sub_add_cancel] at h2
    refine h2.trans (add_le_add (ENNReal.rpow_le_rpow (hbd _ h1) hp.le) ((hsum S).2.trans ?_))
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (ENNReal.sum_le_tsum S)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_comm]
  have hlim' : Tendsto (fun S : Finset (ℤ × Cube n) =>
      (K * tentNormOf m β q q r fun z => f z - ∑ i ∈ S, l i • a i z) ^ p
        + M ^ p * ∑' i, ‖l i‖ₑ ^ p) atTop (𝓝 (0 + M ^ p * ∑' i, ‖l i‖ₑ ^ p)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have h1 := ENNReal.Tendsto.const_mul hlim (Or.inr hK)
    rw [mul_zero] at h1
    have h2 := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h1
    rwa [ENNReal.zero_rpow_of_pos hp] at h2
  have h3 : Φ f ^ p ≤ M ^ p * ∑' i, ‖l i‖ₑ ^ p := by
    have := ge_of_tendsto' hlim' hbound
    rwa [zero_add] at this
  calc Φ f = (Φ f ^ p) ^ p⁻¹ := by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', rpow_one]
    _ ≤ (M ^ p * ∑' i, ‖l i‖ₑ ^ p) ^ p⁻¹ := by gcongr
    _ = M * (∑' i, ‖l i‖ₑ ^ p) ^ p⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hp.ne', rpow_one]
    _ ≤ M * (C * tentNormOf m β (ENNReal.ofReal p) q r f) := by gcongr
    _ = _ := by ring

variable (E 𝕜) in
/-- The tent space `T^{p,q,r}_β` as a space of functions. -/
def tentSubmodule (n : ℕ) [NeZero n] (m β : ℝ) {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Submodule 𝕜 (ℝ × Space n → E) where
  carrier := {f | MemTent m β p q r f}
  add_mem' hf hg := MemTent.add hp hq hr hf hg
  zero_mem' := memTent_zero m β hp hq hr
  smul_mem' c _ hf := MemTent.smul hp hq hr c hf

variable (𝕜) in
include 𝕜 in
/-- The functions in both `T^{p,q,r}_β` and `T^{q,q,r}_β` are dense in `T^{p,q,r}_β`. -/
theorem exists_approx [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {q r : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hqt : q ≠ ∞) (hpr : ENNReal.ofReal p ≤ r)
    {f : ℝ × Space n → E} (hf : MemTent m β (ENNReal.ofReal p) q r f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℝ × Space n → E, MemTent m β (ENNReal.ofReal p) q r g ∧ MemTent m β q q r g ∧
      tentNormOf m β (ENNReal.ofReal p) q r (fun z => f z - g z) ^ p ≤ ε := by
  classical
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hq : q ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpq) bot_le)
  have hr : r ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpr) bot_le)
  obtain ⟨C, hC, h⟩ := atomic_decomposition (n := n) (E := E) (𝕜 := 𝕜) hm β hp hpq hr
  obtain ⟨l, a, ha, hsum, -, hl, -⟩ := h f hf
  have hl' : ∑' i, ‖l i‖ₑ ^ p ≠ ∞ := fun ht => by
    rw [ht, ENNReal.top_rpow_of_pos (by positivity)] at hl
    exact ENNReal.mul_ne_top hC hf.2 (top_le_iff.1 hl)
  have hlim := synthesis_tendsto hm hp hp1 hpq hpr le_top hl' ha hsum
  have hlim' := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp hlim
  rw [ENNReal.zero_rpow_of_pos hp] at hlim'
  obtain ⟨S, hS⟩ := (hlim'.eventually (Iic_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  have hmem : ∀ p' : ℝ≥0∞, p' ≠ 0 → p' ≠ ∞ → MemTent m β p' q r fun z => ∑ i ∈ S, l i • a i z :=
    fun p' h0 ht => memTent_sum h0 hq hr S fun i _ =>
      ((ha i).memTent hm h0 ht le_top hq hr).smul h0 hq hr (l i)
  exact ⟨_, hmem _ hp' ofReal_ne_top, hmem _ hq hqt, hS⟩

theorem tentNormOf_neg {m β : ℝ} {p q r : ℝ≥0∞} (f : ℝ × Space n → E) :
    tentNormOf m β p q r (fun z => -f z) = tentNormOf m β p q r f := by
  unfold tentNormOf; simp_rw [enorm_neg]

/-- **Extrapolation and extension of linear operators.** Let `0 < p ≤ min(1, q, r)` and `q < ∞`. Let `Y` be a
complete `p`-normed space; its topology is described by the subadditive function `‖·‖`, which is the `p`-th
power of the `p`-norm, so that `‖c y‖ = |c|^p ‖y‖`. A linear operator `T : T^{q,q,r}_β → Y` which is bounded,
and bounded by `M` on atoms, agrees on the intersection of the spaces with a linear operator on
`T^{p,q,r}_β` of norm at most `C M`, and there is only one bounded linear operator with this property. -/
theorem extension_from_atoms [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {q r : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hqt : q ≠ ∞)
    (hpr : ENNReal.ofReal p ≤ r) (hp' : ENNReal.ofReal p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {Y : Type*} [NormedAddCommGroup Y] [Module 𝕜 Y] [CompleteSpace Y]
    (hY : ∀ (c : 𝕜) (y : Y), ‖c • y‖ₑ = ‖c‖ₑ ^ p * ‖y‖ₑ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (T : tentSubmodule E 𝕜 n m β hq hq hr →ₗ[𝕜] Y) (K M : ℝ≥0∞),
      K ≠ ∞ → M ≠ ∞ →
      (∀ f, ‖T f‖ₑ ≤ (K * tentNormOf m β q q r (f : ℝ × Space n → E)) ^ p) →
      (∀ f : tentSubmodule E 𝕜 n m β hq hq hr, IsAtom m β p q r ∞ (f : ℝ × Space n → E) →
        ‖T f‖ₑ ≤ M ^ p) →
      ∃ T' : tentSubmodule E 𝕜 n m β hp' hq hr →ₗ[𝕜] Y,
        (∀ (f : ℝ × Space n → E) (h : f ∈ tentSubmodule E 𝕜 n m β hp' hq hr)
          (h' : f ∈ tentSubmodule E 𝕜 n m β hq hq hr), T' ⟨f, h⟩ = T ⟨f, h'⟩) ∧
        (∀ f, ‖T' f‖ₑ
          ≤ (C * M * tentNormOf m β (ENNReal.ofReal p) q r (f : ℝ × Space n → E)) ^ p) ∧
        ∀ T'' : tentSubmodule E 𝕜 n m β hp' hq hr →ₗ[𝕜] Y,
          (∀ (f : ℝ × Space n → E) (h : f ∈ tentSubmodule E 𝕜 n m β hp' hq hr)
            (h' : f ∈ tentSubmodule E 𝕜 n m β hq hq hr), T'' ⟨f, h⟩ = T ⟨f, h'⟩) →
          (∃ K' : ℝ≥0∞, K' ≠ ∞ ∧ ∀ f, ‖T'' f‖ₑ
            ≤ (K' * tentNormOf m β (ENNReal.ofReal p) q r (f : ℝ × Space n → E)) ^ p) →
          T'' = T' := by
  classical
  obtain ⟨C, hC, hex⟩ := extrapolation_from_atoms (n := n) (E := E) (𝕜 := 𝕜) hm β hp hpq hqt hr
  refine ⟨C, hC, ?_⟩
  set XP := tentSubmodule E 𝕜 n m β hp' hq hr with hXP
  set XQ := tentSubmodule E 𝕜 n m β hq hq hr with hXQ
  intro T K M hK hM hbd hat
  set N : (ℝ × Space n → E) → ℝ≥0∞ := fun f => tentNormOf m β (ENNReal.ofReal p) q r f ^ p with hN
  have hNadd : ∀ f g : ℝ × Space n → E, f ∈ XP → g ∈ XP → N (f + g) ≤ N f + N g := fun f g hf hg =>
    tentNormOf_add_rpow_le hp hp1 le_rfl hpq hpr hf.1 hg.1
  have hNneg : ∀ f g : ℝ × Space n → E, N (f - g) = N (g - f) := fun f g => by
    have := tentNormOf_neg (m := m) (β := β) (p := ENNReal.ofReal p) (q := q) (r := r) (g - f)
    simp only [hN]
    rw [← this]
    congr 2; funext z; simp
  set D : ℝ≥0∞ := (C * M) ^ p with hD
  have hDt : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.mul_ne_top hC hM)
  -- the estimate on the intersection
  have hest : ∀ (g : ℝ × Space n → E) (_ : g ∈ XP) (h' : g ∈ XQ), ‖T ⟨g, h'⟩‖ₑ ≤ D * N g := by
    intro g h h'
    set Φ : (ℝ × Space n → E) → ℝ≥0∞ := fun f => if hf : f ∈ XQ then ‖T ⟨f, hf⟩‖ₑ ^ p⁻¹ else 0 with hΦ
    have hΦp : ∀ f (hf : f ∈ XQ), Φ f = ‖T ⟨f, hf⟩‖ₑ ^ p⁻¹ := fun f hf => dif_pos hf
    have hcancel : ∀ a : ℝ≥0∞, (a ^ p⁻¹) ^ p = a := fun a => by
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', rpow_one]
    have hcancel' : ∀ a : ℝ≥0∞, (a ^ p) ^ p⁻¹ = a := fun a => by
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', rpow_one]
    have h1 := hex Φ K M hK ?_ ?_ ?_ ?_ g h h'
    · rw [hΦp g h', ENNReal.rpow_inv_le_iff hp] at h1
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le] at h1
    · intro f g hf hg
      have hfg : (fun z => f z + g z) ∈ XQ := XQ.add_mem hf hg
      rw [hΦp _ hfg, hΦp f hf, hΦp g hg, hcancel, hcancel, hcancel]
      have : (⟨fun z => f z + g z, hfg⟩ : XQ) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
      rw [this, map_add]
      exact enorm_add_le _ _
    · intro c f hf
      have hcf : (fun z => c • f z) ∈ XQ := XQ.smul_mem c hf
      rw [hΦp _ hcf, hΦp f hf]
      have : (⟨fun z => c • f z, hcf⟩ : XQ) = c • ⟨f, hf⟩ := rfl
      rw [this, map_smul, hY, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hcancel']
    · intro f hf
      rw [hΦp f hf, ENNReal.rpow_inv_le_iff hp]
      exact hbd ⟨f, hf⟩
    · intro a ha
      have haQ : a ∈ XQ := ha.memTent hm hq hqt le_top hq hr
      rw [hΦp a haQ, ENNReal.rpow_inv_le_iff hp]
      exact hat ⟨a, haQ⟩ ha
  have hdiff : ∀ (f g g' : ℝ × Space n → E), f ∈ XP → ∀ (_ : g ∈ XP) (h2 : g ∈ XQ) (_ : g' ∈ XP)
      (h4 : g' ∈ XQ), ‖T ⟨g, h2⟩ - T ⟨g', h4⟩‖ₑ ≤ D * (N (f - g) + N (f - g')) := by
    intro f g g' hf h1 h2 h3 h4
    have h5 := hest (g - g') (XP.sub_mem h1 h3) (XQ.sub_mem h2 h4)
    have h6 : (⟨g - g', XQ.sub_mem h2 h4⟩ : XQ) = ⟨g, h2⟩ - ⟨g', h4⟩ := rfl
    rw [h6, map_sub] at h5
    refine h5.trans ?_
    gcongr
    have h7 := hNadd (g - f) (f - g') (XP.sub_mem h1 hf) (XP.sub_mem hf h3)
    rwa [sub_add_sub_cancel, hNneg g f] at h7
  -- the values of the extension
  set Rel : (ℝ × Space n → E) → Y → Prop := fun f y => ∀ ε : ℝ≥0∞, ε ≠ 0 →
    ∃ (g : ℝ × Space n → E) (_ : g ∈ XP) (h2 : g ∈ XQ), N (f - g) ≤ ε ∧ ‖y - T ⟨g, h2⟩‖ₑ ≤ ε
    with hRel
  have hRex : ∀ f ∈ XP, ∃ y, Rel f y := by
    intro f hf
    have h1 : ∀ k : ℕ, ∃ g : ℝ × Space n → E, g ∈ XP ∧ g ∈ XQ ∧ N (f - g) ≤ (2 ^ k)⁻¹ := fun k =>
      exists_approx (𝕜 := 𝕜) hm β hp hp1 hpq hqt hpr hf (by simp)
    choose g hg1 hg2 hg3 using h1
    have h2 : ∀ k, edist (T ⟨g k, hg2 k⟩) (T ⟨g (k + 1), hg2 (k + 1)⟩) ≤ (2 * D) / 2 ^ k := by
      intro k
      rw [edist_eq_enorm_sub]
      refine (hdiff f _ _ hf (hg1 k) (hg2 k) (hg1 (k + 1)) (hg2 (k + 1))).trans ?_
      have h3 : N (f - g (k + 1)) ≤ (2 ^ k)⁻¹ := (hg3 (k + 1)).trans
        (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two k.le_succ))
      calc D * (N (f - g k) + N (f - g (k + 1))) ≤ D * ((2 ^ k)⁻¹ + (2 ^ k)⁻¹) := by
            gcongr; exact hg3 k
        _ = _ := by rw [div_eq_mul_inv]; ring
    have h4D : 4 * D ≠ ∞ := ENNReal.mul_ne_top ofNat_ne_top hDt
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_geometric_two (2 * D)
      (ENNReal.mul_ne_top ofNat_ne_top hDt) h2)
    have h5 := fun k => edist_le_of_edist_le_geometric_two_of_tendsto (2 * D) h2 hy k
    refine ⟨y, fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt
      (ENNReal.div_pos hε (ENNReal.add_ne_top.2 ⟨h4D, one_ne_top⟩)).ne'
    have h6 : (4 * D + 1) * (2 ^ k)⁻¹ ≤ ε := by
      have h7 : (4 * D + 1) * (ε / (4 * D + 1)) ≤ ε := ENNReal.mul_div_le
      refine le_trans ?_ h7
      gcongr
      rw [ENNReal.inv_pow]; exact hk.le
    refine ⟨g k, hg1 k, hg2 k, (hg3 k).trans (le_trans ?_ h6), ?_⟩
    · exact le_mul_of_one_le_left (zero_le) le_add_self
    · rw [← edist_eq_enorm_sub, edist_comm]
      refine (h5 k).trans (le_trans ?_ h6)
      rw [div_eq_mul_inv, show (2 : ℝ≥0∞) * (2 * D) = 4 * D by ring]; gcongr; exact le_self_add
  have hzero : ∀ {a B : ℝ≥0∞}, B ≠ ∞ → (∀ ε : ℝ≥0∞, ε ≠ 0 → a ≤ B * ε) → a = 0 := by
    intro a B hB h
    by_contra ha
    have hB1 : B + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hB, one_ne_top⟩
    by_cases hat' : a = ∞
    · have := h 1 one_ne_zero
      rw [mul_one, hat', top_le_iff] at this
      exact hB this
    · have h1 := h (a / (2 * (B + 1)))
        (ENNReal.div_pos ha (ENNReal.mul_ne_top ofNat_ne_top hB1)).ne'
      have h2 : B * (a / (2 * (B + 1))) ≤ a / 2 := by
        calc B * (a / (2 * (B + 1))) ≤ (B + 1) * (a / (2 * (B + 1))) := by gcongr; exact le_self_add
          _ = a / 2 := by
            rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ofNat_ne_top),
              div_eq_mul_inv]
            calc _ = a * 2⁻¹ * ((B + 1) * (B + 1)⁻¹) := by ring
              _ = _ := by rw [ENNReal.mul_inv_cancel (by simp) hB1, mul_one]
      exact absurd (h1.trans h2) (not_le.2 (ENNReal.half_lt_self ha hat'))
  have hRun : ∀ f ∈ XP, ∀ y y', Rel f y → Rel f y' → y = y' := by
    intro f hf y y' h h'
    rw [← sub_eq_zero, ← enorm_eq_zero]
    refine hzero (B := 2 + 2 * D) (by finiteness) fun ε hε => ?_
    obtain ⟨g, h1, h2, h3, h4⟩ := h ε hε
    obtain ⟨g', h1', h2', h3', h4'⟩ := h' ε hε
    have h5 := hdiff f g g' hf h1 h2 h1' h2'
    have h6 : y - y' = (y - T ⟨g, h2⟩) + (T ⟨g, h2⟩ - T ⟨g', h2'⟩) + -(y' - T ⟨g', h2'⟩) := by abel
    calc ‖y - y'‖ₑ ≤ ‖y - T ⟨g, h2⟩‖ₑ + ‖T ⟨g, h2⟩ - T ⟨g', h2'⟩‖ₑ + ‖y' - T ⟨g', h2'⟩‖ₑ := by
          rw [h6, ← enorm_neg (y' - T ⟨g', h2'⟩)]
          exact (enorm_add_le _ _).trans (by gcongr; exact enorm_add_le _ _)
      _ ≤ ε + D * (ε + ε) + ε := by
          gcongr
          exact h5.trans (by gcongr)
      _ = _ := by ring
  have hRadd : ∀ f f' y y', f ∈ XP → f' ∈ XP → Rel f y → Rel f' y' → Rel (f + f') (y + y') := by
    intro f f' y y' hf hf' h h' ε hε
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨g, h1, h2, h3, h4⟩ := h _ hε2
    obtain ⟨g', h1', h2', h3', h4'⟩ := h' _ hε2
    refine ⟨g + g', XP.add_mem h1 h1', XQ.add_mem h2 h2', ?_, ?_⟩
    · rw [add_sub_add_comm]
      refine (hNadd _ _ (XP.sub_mem hf h1) (XP.sub_mem hf' h1')).trans ?_
      exact (add_le_add h3 h3').trans (ENNReal.add_halves ε).le
    · have h5 : (⟨g + g', XQ.add_mem h2 h2'⟩ : XQ) = ⟨g, h2⟩ + ⟨g', h2'⟩ := rfl
      rw [h5, map_add, add_sub_add_comm]
      exact (enorm_add_le _ _).trans ((add_le_add h4 h4').trans (ENNReal.add_halves ε).le)
  have hRsmul : ∀ (c : 𝕜) f y, f ∈ XP → Rel f y → Rel (c • f) (c • y) := by
    intro c f y hf h ε hε
    have hct : ‖c‖ₑ ^ p + 1 ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hp.le enorm_ne_top, one_ne_top⟩
    obtain ⟨g, h1, h2, h3, h4⟩ := h (ε / (‖c‖ₑ ^ p + 1)) (ENNReal.div_pos hε hct).ne'
    have h5 : ‖c‖ₑ ^ p * (ε / (‖c‖ₑ ^ p + 1)) ≤ ε := by
      refine le_trans ?_ (ENNReal.mul_div_le (a := ‖c‖ₑ ^ p + 1) (b := ε))
      gcongr; exact le_self_add
    refine ⟨c • g, XP.smul_mem c h1, XQ.smul_mem c h2, ?_, ?_⟩
    · have h6 := tentNormOf_smul (m := m) (β := β) hp' hq hr c (f - g)
      have h7 : N (c • f - c • g) = ‖c‖ₑ ^ p * N (f - g) := by
        rw [← smul_sub]
        simp only [hN]
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← h6]; rfl
      rw [h7]
      exact le_trans (by gcongr) h5
    · have h6 : (⟨c • g, XQ.smul_mem c h2⟩ : XQ) = c • ⟨g, h2⟩ := rfl
      rw [h6, map_smul, ← smul_sub, hY]
      exact le_trans (by gcongr) h5
  have hRbd : ∀ f y, f ∈ XP → Rel f y → ‖y‖ₑ ≤ D * N f := by
    intro f y hf h
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (ε : ℝ≥0∞) / (1 + D) ≠ 0 :=
      (ENNReal.div_pos (by exact_mod_cast hε.ne') (by finiteness)).ne'
    obtain ⟨g, h1, h2, h3, h4⟩ := h _ hε'
    have h5 := hNadd (g - f) f (XP.sub_mem h1 hf) hf
    rw [sub_add_cancel, hNneg] at h5
    calc ‖y‖ₑ = ‖(y - T ⟨g, h2⟩) + T ⟨g, h2⟩‖ₑ := by rw [sub_add_cancel]
      _ ≤ ε / (1 + D) + D * (ε / (1 + D) + N f) :=
          (enorm_add_le _ _).trans (add_le_add h4 ((hest g h1 h2).trans (by
            gcongr; exact h5.trans (by gcongr))))
      _ = D * N f + (1 + D) * (ε / (1 + D)) := by ring
      _ ≤ _ := by gcongr; exact ENNReal.mul_div_le
  choose! S hS using hRex
  refine ⟨{ toFun := fun f => S f, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, ?_, ?_, ?_⟩
  · exact hRun _ (f + g).2 _ _ (hS _ (f + g).2) (hRadd _ _ _ _ f.2 g.2 (hS _ f.2) (hS _ g.2))
  · exact hRun _ (c • f).2 _ _ (hS _ (c • f).2) (hRsmul c _ _ f.2 (hS _ f.2))
  · intro f h h'
    refine hRun f h _ _ (hS f h) fun ε _ => ⟨f, h, h', ?_, by
      rw [sub_self, enorm_zero]; exact zero_le⟩
    have h1 : N (f - f) = 0 := by
      have := tentNormOf_smul (m := m) (β := β) hp' hq hr (0 : 𝕜) f
      simp only [hN]
      rw [sub_self, show (0 : ℝ × Space n → E) = fun z => (0 : 𝕜) • f z by funext z; simp, this]
      simp [hp]
    rw [h1]; exact zero_le
  · intro f
    refine (hRbd _ _ f.2 (hS _ f.2)).trans (le_of_eq ?_)
    rw [hD, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  · rintro T'' hag ⟨K', hK', hK''⟩
    ext f
    refine hRun _ f.2 _ _ (fun ε hε => ?_) (hS _ f.2)
    have hKt : K' ^ p + 1 ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hp.le hK', one_ne_top⟩
    obtain ⟨g, h1, h2, h3⟩ := exists_approx (𝕜 := 𝕜) hm β hp hp1 hpq hqt hpr f.2
      (ENNReal.div_pos hε hKt).ne'
    have h4 : (K' ^ p + 1) * (ε / (K' ^ p + 1)) ≤ ε := ENNReal.mul_div_le
    refine ⟨g, h1, h2, h3.trans (le_trans ?_ h4), ?_⟩
    · exact le_mul_of_one_le_left (zero_le) le_add_self
    · rw [← hag g h1 h2, ← map_sub]
      refine (hK'' _).trans (le_trans ?_ h4)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      gcongr
      · exact le_self_add
      · exact h3

end WhitneyTentSpaces
