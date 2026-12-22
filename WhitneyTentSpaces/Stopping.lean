import WhitneyTentSpaces.DyadicGeometry

/-! # Stopping families of dyadic cubes and the change of aperture -/

open MeasureTheory ENNReal Set

namespace WhitneyTentSpaces

variable {n : ℕ}

/-- The square function type functional `(∑_Q (U_Q 1_{E_Q}(x))^q)^{1/q}`. -/
noncomputable def sq (q : ℝ≥0∞) (E : Cube n → Set (Space n)) (U : Cube n → ℝ≥0∞) (x : Space n) :
    ℝ≥0∞ := nrm q Measure.count fun Q => (E Q).indicator (fun _ => U Q) x

theorem measurable_sq (q : ℝ≥0∞) {E : Cube n → Set (Space n)} (hE : ∀ Q, MeasurableSet (E Q))
    (U : Cube n → ℝ≥0∞) : Measurable (sq q E U) := by
  refine measurable_nrm (F := fun x Q => (E Q).indicator (fun _ => U Q) x) ?_
  exact measurable_from_prod_countable_left fun Q =>
    show Measurable ((E Q).indicator fun _ => U Q) from measurable_const.indicator (hE Q)

theorem le_sq {q : ℝ≥0∞} (h0 : q ≠ 0) (E : Cube n → Set (Space n)) (U : Cube n → ℝ≥0∞) {Q : Cube n}
    {x : Space n} (hx : x ∈ E Q) : U Q ≤ sq q E U x := by
  refine le_trans (le_of_eq ?_) (le_nrm_count h0 _ Q)
  simp [hx]

theorem sq_mono {q : ℝ≥0∞} {E E' : Cube n → Set (Space n)} {U U' : Cube n → ℝ≥0∞} {x : Space n}
    (h : ∀ Q, x ∈ E Q → U Q ≠ 0 → x ∈ E' Q ∧ U Q ≤ U' Q) : sq q E U x ≤ sq q E' U' x := by
  refine nrm_mono fun Q => ?_
  by_cases hx : x ∈ E Q
  · by_cases hU : U Q = 0
    · simp [hU]
    · simp [hx, (h Q hx hU).1, (h Q hx hU).2]
  · simp [hx]

/-! ### Dyadic layers -/

/-- The constant `(1 - 2^{-p})^{-1}`. -/
noncomputable def layerC (p : ℝ) : ℝ≥0∞ := (1 - (2 : ℝ≥0∞) ^ (-p))⁻¹

theorem layerC_ne_top {p : ℝ} (hp : 0 < p) : layerC p ≠ ∞ := by
  have : (2 : ℝ≥0∞) ^ (-p) < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt this).ne'

theorem layerC_ne_zero (p : ℝ) : layerC p ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top one_ne_top tsub_le_self)

theorem two_zpow_ne_zero (k : ℤ) : (2 : ℝ≥0∞) ^ k ≠ 0 :=
  (ENNReal.zpow_pos two_ne_zero ofNat_ne_top k).ne'

theorem two_zpow_ne_top (k : ℤ) : (2 : ℝ≥0∞) ^ k ≠ ∞ :=
  ENNReal.zpow_ne_top two_ne_zero ofNat_ne_top k

theorem two_zpow_succ (k : ℤ) : (2 : ℝ≥0∞) ^ (k + 1) = 2 * 2 ^ k := by
  rw [ENNReal.zpow_add two_ne_zero ofNat_ne_top, zpow_one, mul_comm]

theorem layer_sum {p : ℝ} (hp : 0 < p) (a : ℝ≥0∞) :
    ∑' k : ℤ, (if (2 : ℝ≥0∞) ^ k < a then ((2 : ℝ≥0∞) ^ k) ^ p else 0) ≤ layerC p * a ^ p := by
  by_cases h0 : a = 0
  · simp [h0]
  by_cases ht : a = ∞
  · simp [ht, hp, ENNReal.mul_top (layerC_ne_zero p)]
  obtain ⟨k₀, h1, h2⟩ := ENNReal.exists_mem_Ioc_zpow h0 ht one_lt_two ofNat_ne_top
  have hinj : Function.Injective fun i : ℕ => k₀ - (i : ℤ) := fun i j h => by
    simp only at h; omega
  rw [← hinj.tsum_eq]
  · calc ∑' i : ℕ, (if (2 : ℝ≥0∞) ^ (k₀ - (i : ℤ)) < a then ((2 : ℝ≥0∞) ^ (k₀ - (i : ℤ))) ^ p else 0)
        ≤ ∑' i : ℕ, ((2 : ℝ≥0∞) ^ k₀) ^ p * ((2 : ℝ≥0∞) ^ (-p)) ^ i := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          have : ((2 : ℝ≥0∞) ^ (k₀ - (i : ℤ))) ^ p = ((2 : ℝ≥0∞) ^ k₀) ^ p * ((2 : ℝ≥0∞) ^ (-p)) ^ i := by
            rw [← ENNReal.rpow_intCast, ← ENNReal.rpow_intCast, ← ENNReal.rpow_natCast,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_add _ _ two_ne_zero ofNat_ne_top]
            congr 1; push_cast; ring
          split_ifs
          · exact this.le
          · exact zero_le
      _ = ((2 : ℝ≥0∞) ^ k₀) ^ p * layerC p := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; rfl
      _ ≤ _ := by rw [mul_comm]; gcongr
  · intro k hk
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
    have h3 : k < k₀ + 1 := by
      by_contra hcon
      exact absurd (hk.1.trans_le h2)
        (not_lt.2 (ENNReal.zpow_le_of_le one_le_two (not_lt.1 hcon)))
    exact ⟨(k₀ - k).toNat, by simp only; omega⟩

/-! ### Maximal cubes -/

/-- The maximal cubes of a family. -/
def maxl (F : Set (Cube n)) : Set (Cube n) :=
  {J | J ∈ F ∧ ∀ R ∈ F, J.1 ≤ R.1 → carrier J ⊆ carrier R → R = J}

theorem exists_maxl {F : Set (Cube n)} (hb : ∃ N : ℤ, ∀ Q ∈ F, Q.1 ≤ N) {Q : Cube n} (hQ : Q ∈ F) :
    ∃ J ∈ maxl F, Q.1 ≤ J.1 ∧ carrier Q ⊆ carrier J := by
  obtain ⟨x, hx⟩ := carrier_nonempty Q
  obtain ⟨N, hN⟩ := hb
  obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := Int.exists_greatest_of_bdd
    (P := fun j => Q.1 ≤ j ∧ cubeAt j x ∈ F) ⟨N, fun j hj => hN _ hj.2⟩
    ⟨Q.1, le_rfl, by rwa [(mem_carrier_iff Q x).1 hx]⟩
  refine ⟨cubeAt j x, ⟨hj2, fun R hR h1 h2 => ?_⟩, hj1, carrier_subset hj1 hx (mem_cubeAt j x)⟩
  have hR' : cubeAt R.1 x = R := (mem_carrier_iff R x).1 (h2 (mem_cubeAt j x))
  have h3 : R.1 ≤ j := hj3 R.1 ⟨hj1.trans h1, by rwa [hR']⟩
  have h4 : R.1 = j := le_antisymm h3 h1
  rw [← hR', h4]

theorem maxl_unique {F : Set (Cube n)} {J J' : Cube n} (h : J ∈ maxl F) (h' : J' ∈ maxl F)
    {x : Space n} (hx : x ∈ carrier J) (hx' : x ∈ carrier J') : J = J' := by
  rcases le_total J.1 J'.1 with hl | hl
  · exact (h.2 J' h'.1 hl (carrier_subset hl hx hx')).symm
  · exact h'.2 J h.1 hl (carrier_subset hl hx' hx)

theorem sum_maxl_le {F : Set (Cube n)} {O : Set (Space n)} (hO : MeasurableSet O) {D : ℝ≥0∞}
    (hF : ∀ J ∈ F, volume (carrier J) ≤ D * volume (carrier J ∩ O)) :
    ∑' J : Cube n, (maxl F).indicator (fun J => volume (carrier J)) J ≤ D * volume O := by
  rw [← tsum_subtype (maxl F) fun J => volume (carrier J)]
  calc ∑' J : maxl F, volume (carrier (J : Cube n))
      ≤ ∑' J : maxl F, D * volume (carrier (J : Cube n) ∩ O) :=
        ENNReal.tsum_le_tsum fun J => hF J J.2.1
    _ = D * volume (⋃ J : maxl F, carrier (J : Cube n) ∩ O) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion]
        · intro J J' hne
          refine Set.disjoint_left.2 fun x hx hx' => hne (Subtype.ext ?_)
          exact maxl_unique J.2 J'.2 hx.1 hx'.1
        · exact fun J => (measurableSet_carrier _).inter hO
    _ ≤ _ := by
        gcongr
        exact iUnion_subset fun J => inter_subset_right

/-! ### Stopping classes -/

/-- The cubes which belong to the family of index `k`, not to that of index `k + 1`, and are contained
in the maximal cube `J` of the family of index `k`. -/
def cls (Fam : ℤ → Set (Cube n)) (i : ℤ × Cube n) : Set (Cube n) :=
  {Q | Q ∈ Fam i.1 ∧ Q ∉ Fam (i.1 + 1) ∧ i.2 ∈ maxl (Fam i.1) ∧ Q.1 ≤ i.2.1 ∧
    carrier Q ⊆ carrier i.2}

theorem exists_cls {Fam : ℤ → Set (Cube n)} (ha : Antitone Fam)
    (hb : ∀ k, ∃ N : ℤ, ∀ Q ∈ Fam k, Q.1 ≤ N) {Q : Cube n} (h1 : ∃ k, Q ∈ Fam k)
    (h2 : ∃ k, Q ∉ Fam k) : ∃ i, Q ∈ cls Fam i := by
  obtain ⟨l, hl⟩ := h2
  obtain ⟨k, hk, hk'⟩ := Int.exists_greatest_of_bdd (P := fun k => Q ∈ Fam k)
    ⟨l, fun z hz => by
      by_contra hcon
      exact hl (ha (not_le.1 hcon).le hz)⟩ h1
  obtain ⟨J, hJ, hJ1, hJ2⟩ := exists_maxl (hb k) hk
  exact ⟨(k, J), hk, fun h => by have := hk' _ h; omega, hJ, hJ1, hJ2⟩

theorem cls_unique {Fam : ℤ → Set (Cube n)} (ha : Antitone Fam) {Q : Cube n} {i i' : ℤ × Cube n}
    (h : Q ∈ cls Fam i) (h' : Q ∈ cls Fam i') : i = i' := by
  obtain ⟨k, J⟩ := i
  obtain ⟨k', J'⟩ := i'
  have hk : k = k' := by
    rcases lt_trichotomy k k' with hl | hl | hl
    · exact absurd (ha (show k + 1 ≤ k' by omega) h'.1) h.2.1
    · exact hl
    · exact absurd (ha (show k' + 1 ≤ k by omega) h.1) h'.2.1
  subst hk
  obtain ⟨x, hx⟩ := carrier_nonempty Q
  exact Prod.ext rfl (maxl_unique h.2.2.1 h'.2.2.1 (h.2.2.2.2 hx) (h'.2.2.2.2 hx))

/-- The packing estimate for the maximal cubes of the level sets of a function. -/
theorem sum_cls_le {Fam : ℤ → Set (Cube n)} {B : Space n → ℝ≥0∞} (hB : Measurable B) {D : ℝ≥0∞}
    (hF : ∀ k, ∀ J ∈ Fam k, volume (carrier J) ≤ D * volume (carrier J ∩ {x | (2 : ℝ≥0∞) ^ k < B x}))
    {p : ℝ} (hp : 0 < p) :
    ∑' i : ℤ × Cube n, (maxl (Fam i.1)).indicator
      (fun J => ((2 : ℝ≥0∞) ^ i.1) ^ p * volume (carrier J)) i.2
      ≤ D * layerC p * ∫⁻ x, B x ^ p := by
  have hm : ∀ k : ℤ, MeasurableSet {x | (2 : ℝ≥0∞) ^ k < B x} := fun k =>
    measurableSet_lt measurable_const hB
  rw [ENNReal.tsum_prod']
  calc ∑' k : ℤ, ∑' J : Cube n, (maxl (Fam k)).indicator
        (fun J => ((2 : ℝ≥0∞) ^ k) ^ p * volume (carrier J)) J
      ≤ ∑' k : ℤ, ((2 : ℝ≥0∞) ^ k) ^ p * (D * volume {x | (2 : ℝ≥0∞) ^ k < B x}) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        simp_rw [indicator_const_mul]
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact sum_maxl_le (hm k) (hF k)
    _ = D * ∑' k : ℤ, ∫⁻ x, (if (2 : ℝ≥0∞) ^ k < B x then ((2 : ℝ≥0∞) ^ k) ^ p else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        have : (fun x => if (2 : ℝ≥0∞) ^ k < B x then ((2 : ℝ≥0∞) ^ k) ^ p else 0)
            = {x | (2 : ℝ≥0∞) ^ k < B x}.indicator fun _ => ((2 : ℝ≥0∞) ^ k) ^ p := by
          ext x; simp [indicator_apply]
        rw [this, lintegral_indicator_const (hm k)]
        ring
    _ = D * ∫⁻ x, ∑' k : ℤ, (if (2 : ℝ≥0∞) ^ k < B x then ((2 : ℝ≥0∞) ^ k) ^ p else 0) := by
        rw [lintegral_tsum]
        exact fun k => (Measurable.ite (hm k) measurable_const measurable_const).aemeasurable
    _ ≤ D * ∫⁻ x, layerC p * B x ^ p := by
        gcongr with x
        exact layer_sum hp (B x)
    _ = _ := by rw [lintegral_const_mul _ (hB.pow_const _), mul_assoc]

/-- The sides of the cubes which meet the level sets in a fixed proportion are bounded. -/
theorem bdd_of_volume_le [NeZero n] {F : Set (Cube n)} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hF : ∀ J ∈ F, volume (carrier J) ≤ c) : ∃ N : ℤ, ∀ Q ∈ F, Q.1 ≤ N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt c.toReal one_lt_two
  refine ⟨N, fun Q hQ => ?_⟩
  by_contra hcon
  have h1 := hF Q hQ
  rw [volume_carrier, ENNReal.ofReal_le_iff_le_toReal hc] at h1
  have h2 : (2 : ℝ) ^ N ≤ side Q := by
    rw [side, ← zpow_natCast]
    exact zpow_le_zpow_right₀ one_le_two (not_le.1 hcon).le
  have h3 : (1 : ℝ) ≤ side Q := le_trans (one_le_pow₀ one_le_two) h2
  have h4 : side Q ≤ side Q ^ n := le_self_pow₀ h3 (NeZero.ne n)
  linarith

/-- Chebyshev's inequality for the level sets. -/
theorem level_volume_le {B : Space n → ℝ≥0∞} (hB : Measurable B) {p : ℝ} (hp : 0 < p) (k : ℤ) :
    ((2 : ℝ≥0∞) ^ k) ^ p * volume {x | (2 : ℝ≥0∞) ^ k < B x} ≤ ∫⁻ x, B x ^ p := by
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (hB.pow_const p).aemeasurable (((2 : ℝ≥0∞) ^ k) ^ p))
  refine mul_le_mul_right (measure_mono fun x hx => ?_) _
  exact ENNReal.rpow_le_rpow (le_of_lt (show (2 : ℝ≥0∞) ^ k < B x from hx)) hp.le

theorem level_volume_ne_top {B : Space n → ℝ≥0∞} (hB : Measurable B) {p : ℝ} (hp : 0 < p)
    (hfin : ∫⁻ x, B x ^ p ≠ ∞) (k : ℤ) : volume {x | (2 : ℝ≥0∞) ^ k < B x} ≠ ∞ := by
  intro h
  have := level_volume_le hB hp k
  rw [h, ENNReal.mul_top] at this
  · exact hfin (top_le_iff.1 this)
  · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 (two_zpow_ne_zero k)) (two_zpow_ne_top k)).ne'

/-- The volumes of the level sets are arbitrarily small. -/
theorem exists_level_volume_lt {B : Space n → ℝ≥0∞} (hB : Measurable B) {p : ℝ} (hp : 0 < p)
    (hfin : ∫⁻ x, B x ^ p ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ k : ℤ, volume {x | (2 : ℝ≥0∞) ^ k < B x} < ε := by
  by_contra! hcon
  have h1 : ∀ N : ℕ, (N : ℝ≥0∞) ^ p * ε ≤ ∫⁻ x, B x ^ p := by
    intro N
    refine le_trans ?_ (level_volume_le hB hp N)
    have : (N : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (N : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast N.lt_two_pow_self.le
    have h2 := hcon N
    gcongr
  have h3 : ∀ N : ℕ, (N : ℝ≥0∞) ≤ ((∫⁻ x, B x ^ p) / ε) ^ p⁻¹ := fun N => by
    rw [ENNReal.le_rpow_inv_iff hp]
    exact ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inr hfin) |>.2 (h1 N)
  have h4 : ((∫⁻ x, B x ^ p) / ε) ^ p⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le) (ENNReal.div_ne_top hfin hε)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt h4
  exact absurd (h3 N) (not_le.2 hN)

end WhitneyTentSpaces
