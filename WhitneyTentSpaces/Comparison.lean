import WhitneyTentSpaces.TentSpaces

/-! # Comparison of the continuous functional with dyadic Whitney boxes -/

open MeasureTheory ENNReal Set

namespace WhitneyTentSpaces

variable {n : ℕ}

/-- The height `ℓ(Q)^m` of a Whitney box. -/
noncomputable def height (m : ℝ) (Q : Cube n) : ℝ := side Q ^ m

theorem height_pos (m : ℝ) (Q : Cube n) : 0 < height m Q := Real.rpow_pos_of_pos (side_pos Q) m

/-- The weighted average over a Whitney box,
`ℓ(Q)^{m/q - mβ} (⨍_{W_Q} F^r)^{1/r}`. -/
noncomputable def coef (m β : ℝ) (q r : ℝ≥0∞) (F : ℝ × Space n → ℝ≥0∞) (Q : Cube n) : ℝ≥0∞ :=
  ENNReal.ofReal (height m Q) ^ q.toReal⁻¹ *
    (ENNReal.ofReal (height m Q ^ (-β)) * avg r volume (whitneyBox m Q) F)

theorem weight_le {β t τ L : ℝ} (ht : 0 < t) (hτ : 0 < τ) (hL : 1 ≤ L) (h1 : t ≤ L * τ)
    (h2 : τ ≤ L * t) : t ^ (-β) ≤ L ^ |β| * τ ^ (-β) := by
  have hL0 : 0 < L := by linarith
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    have h3 : τ / L ≤ t := by rw [div_le_iff₀ hL0]; linarith
    calc t ^ (-β) ≤ (τ / L) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
      _ = _ := by
          rw [Real.div_rpow hτ.le hL0.le, Real.rpow_neg hL0.le β]; field_simp
  · rw [abs_of_nonpos hβ, ← Real.mul_rpow hL0.le hτ.le]
    exact Real.rpow_le_rpow ht.le h1 (by linarith)

theorem cubeAt_side (j : ℤ) (z : Fin n → ℤ) : side ((j, z) : Cube n) = 2 ^ j := rfl

/-- The Whitney boxes near a point `(t, x)`. -/
noncomputable def nbr (j : ℤ) (x : Space n) (e : Fin 2 × (Fin n → Fin 8)) : Cube n :=
  (j - (e.1 : ℕ), fun i => ⌊x i / 2 ^ (j - ((e.1 : ℕ) : ℤ))⌋ + ((e.2 i : ℕ) : ℤ) - 4)

theorem mem_near_nbr (j : ℤ) (x : Space n) (e : Fin 2 × (Fin n → Fin 8)) :
    x ∈ near 5 (nbr j x e) := by
  intro i
  set s : ℝ := 2 ^ (j - ((e.1 : ℕ) : ℤ)) with hs
  have hs0 : 0 < s := by positivity
  have h1 : side (nbr j x e) = s := rfl
  have h2 : (((nbr j x e).2 i : ℤ) : ℝ) = ⌊x i / s⌋ + ((e.2 i : ℕ) : ℝ) - 4 := by
    simp [nbr, hs]
  have h3 := Int.floor_le (x i / s)
  have h4 := Int.lt_floor_add_one (x i / s)
  rw [le_div_iff₀ hs0] at h3
  rw [div_lt_iff₀ hs0] at h4
  have h5 : ((e.2 i : ℕ) : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.1 (e.2 i).2
  have h6 : (0 : ℝ) ≤ ((e.2 i : ℕ) : ℝ) := by positivity
  rw [h1, h2, abs_le]
  constructor <;> nlinarith

theorem abs_coord_le (x y : Space n) (i : Fin n) : |y i - x i| ≤ dist y x := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (y - x) i

theorem radius_le {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) {a : ℝ}
    (h : t ≤ 2 ^ (a * m)) : t ^ m⁻¹ ≤ 2 ^ a := by
  calc t ^ m⁻¹ ≤ ((2 : ℝ) ^ (a * m)) ^ m⁻¹ := Real.rpow_le_rpow ht.le h (by positivity)
    _ = 2 ^ a := by rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp

theorem lt_radius {m : ℝ} (hm : 0 < m) {t : ℝ} {a : ℝ}
    (h : 2 ^ (a * m) < t) : (2 : ℝ) ^ a < t ^ m⁻¹ := by
  calc (2 : ℝ) ^ a = ((2 : ℝ) ^ (a * m)) ^ m⁻¹ := by
        rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp
    _ < _ := Real.rpow_lt_rpow (by positivity) h (by positivity)

theorem whitneyRegion_subset_nbr {m : ℝ} (hm : 0 < m) {j : ℤ} {t : ℝ} {x : Space n}
    (h1 : (2 : ℝ) ^ (((j : ℝ) - 1) * m) < t) (h2 : t ≤ 2 ^ ((j : ℝ) * m)) :
    whitneyRegion m t x ⊆ ⋃ e, whitneyBox m (nbr j x e) := by
  have ht : 0 < t := lt_trans (by positivity) h1
  rintro ⟨s, y⟩ ⟨⟨hs1, hs2⟩, hy⟩
  simp only at hs1 hs2 hy
  have hs0 : 0 < s := lt_trans (by positivity) hs1
  obtain ⟨g, hg1, hg2⟩ := exists_generation hm hs0
  have hgj : g ≤ j := generation_unique hm hg1 (hs2.le.trans h2)
  have hjg : j - 1 ≤ g := by
    refine generation_unique hm (t := s) (j := j - 1) ?_ hg2
    refine lt_trans ?_ hs1
    push_cast
    calc (2 : ℝ) ^ (((j : ℝ) - 1 - 1) * m) = 2 ^ (-m) * 2 ^ (((j : ℝ) - 1) * m) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
      _ < _ := by gcongr
  have hdist : dist y x < 2 ^ j := by
    have := radius_le hm ht h2
    rw [Real.rpow_intCast] at this
    exact lt_of_lt_of_le hy this
  obtain ⟨a, ha⟩ : ∃ a : Fin 2, j - ((a : ℕ) : ℤ) = g := by
    rcases (show g = j ∨ g = j - 1 by omega) with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  have hsj : (2 : ℝ) ^ j ≤ 2 * 2 ^ g := by
    rw [← zpow_one_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have hsg : (0 : ℝ) < 2 ^ g := by positivity
  have hfl : ∀ i, 0 ≤ ⌊y i / 2 ^ g⌋ - ⌊x i / 2 ^ g⌋ + 4 ∧
      ⌊y i / 2 ^ g⌋ - ⌊x i / 2 ^ g⌋ + 4 < 8 := by
    intro i
    have h3 := abs_lt.1 ((abs_coord_le x y i).trans_lt (hdist.trans_le hsj))
    have h4 : x i / 2 ^ g < y i / 2 ^ g + 2 := by
      rw [div_add' _ _ _ hsg.ne']; gcongr; linarith [h3.1]
    have h5 : y i / 2 ^ g < x i / 2 ^ g + 2 := by
      rw [div_add' _ _ _ hsg.ne']; gcongr; linarith [h3.2]
    have h6 := Int.floor_le (x i / 2 ^ g)
    have h7 := Int.lt_floor_add_one (x i / 2 ^ g)
    have h8 := Int.floor_le (y i / 2 ^ g)
    have h9 := Int.lt_floor_add_one (y i / 2 ^ g)
    have h10 : ((⌊x i / 2 ^ g⌋ : ℤ) : ℝ) < ⌊y i / 2 ^ g⌋ + 3 := by linarith
    have h11 : ((⌊y i / 2 ^ g⌋ : ℤ) : ℝ) < ⌊x i / 2 ^ g⌋ + 3 := by linarith
    have h12 : ⌊x i / 2 ^ g⌋ < ⌊y i / 2 ^ g⌋ + 3 := by exact_mod_cast h10
    have h13 : ⌊y i / 2 ^ g⌋ < ⌊x i / 2 ^ g⌋ + 3 := by exact_mod_cast h11
    omega
  refine mem_iUnion.2 ⟨(a, fun i => ⟨(⌊y i / 2 ^ g⌋ - ⌊x i / 2 ^ g⌋ + 4).toNat, by
    have := hfl i; omega⟩), ?_⟩
  have hQ : nbr j x (a, fun i => ⟨(⌊y i / 2 ^ g⌋ - ⌊x i / 2 ^ g⌋ + 4).toNat, by
      have := hfl i; omega⟩) = cubeAt g y := by
    unfold nbr cubeAt
    rw [Prod.ext_iff]
    refine ⟨ha, funext fun i => ?_⟩
    simp only [ha]
    have := (hfl i).1
    omega
  rw [hQ]
  refine ⟨⟨?_, ?_⟩, mem_cubeAt g y⟩
  · rw [lower_eq]; exact hg1
  · rw [side_rpow]; exact hg2

theorem nbr_generation (j : ℤ) (x : Space n) (e : Fin 2 × (Fin n → Fin 8)) :
    (nbr j x e).1 = j ∨ (nbr j x e).1 = j - 1 := by
  obtain ⟨⟨a, ha⟩, e⟩ := e
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl <;> simp [nbr]

/-- The constant which compares the volumes of Whitney boxes and Whitney regions. -/
theorem volume_nbr_le [NeZero n] {m : ℝ} (hm : 0 < m) {j : ℤ} {t : ℝ} {x : Space n}
    (h1 : (2 : ℝ) ^ (((j : ℝ) - 1) * m) < t) (e : Fin 2 × (Fin n → Fin 8)) :
    volume (whitneyBox m (nbr j x e))
      ≤ ENNReal.ofReal (2 ^ m * 2 ^ n) * (volume (Metric.ball (0 : Space n) 1))⁻¹
        * volume (whitneyRegion m t x) := by
  have ht : 0 < t := lt_trans (by positivity) h1
  have hc := sub_pos.2 (two_rpow_neg_lt_one hm)
  have hg : (nbr j x e).1 ≤ j := by rcases nbr_generation j x e with h | h <;> omega
  have hsd : side (nbr j x e) ≤ 2 ^ j := zpow_le_zpow_right₀ one_le_two hg
  have hs0 := side_pos (nbr j x e)
  have hrad := lt_radius hm h1
  have hj : (2 : ℝ) ^ j = 2 * 2 ^ ((j : ℝ) - 1) := by
    rw [← Real.rpow_intCast, Real.rpow_sub two_pos, Real.rpow_one]; ring
  have h3 : side (nbr j x e) ≤ 2 * t ^ m⁻¹ := by linarith
  have h4 : side (nbr j x e) ^ m ≤ 2 ^ m * t := by
    calc side (nbr j x e) ^ m ≤ (2 * t ^ m⁻¹) ^ m := Real.rpow_le_rpow hs0.le h3 hm.le
      _ = _ := by
        rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul ht.le,
          inv_mul_cancel₀ hm.ne', Real.rpow_one]
  have h5 : side (nbr j x e) ^ n ≤ 2 ^ n * (t ^ m⁻¹) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hs0.le h3 n
  rw [volume_whitneyBox, volume_whitneyRegion m ht.le]
  calc ENNReal.ofReal ((1 - 2 ^ (-m)) * side (nbr j x e) ^ m) * ENNReal.ofReal (side (nbr j x e) ^ n)
      ≤ ENNReal.ofReal ((1 - 2 ^ (-m)) * (2 ^ m * t)) * ENNReal.ofReal (2 ^ n * (t ^ m⁻¹) ^ n) := by
        gcongr
    _ = ENNReal.ofReal (2 ^ m * 2 ^ n) * (ENNReal.ofReal ((1 - 2 ^ (-m)) * t)
          * ENNReal.ofReal ((t ^ m⁻¹) ^ n)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ENNReal.ofReal (2 ^ m * 2 ^ n) * (ENNReal.ofReal ((1 - 2 ^ (-m)) * t)
          * ENNReal.ofReal ((t ^ m⁻¹) ^ n)) * ((volume (Metric.ball (0 : Space n) 1))⁻¹
            * volume (Metric.ball (0 : Space n) 1)) := by
        rw [ENNReal.inv_mul_cancel volume_unit_ball_ne_zero volume_unit_ball_ne_top, mul_one]
    _ = _ := by ring

/-- At every point the weighted Whitney average is controlled by one of the Whitney boxes nearby. -/
theorem exists_weighted_le [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {r : ℝ≥0∞} (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (F : ℝ × Space n → ℝ≥0∞) (x : Space n) (j : ℤ) (t : ℝ),
      (2 : ℝ) ^ (((j : ℝ) - 1) * m) < t → t ≤ 2 ^ ((j : ℝ) * m) →
      ∃ Q : Cube n, (Q.1 = j ∨ Q.1 = j - 1) ∧ x ∈ near 5 Q ∧
        weighted m β r F t x
          ≤ C * (ENNReal.ofReal (height m Q ^ (-β)) * avg r volume (whitneyBox m Q) F) := by
  set D := ENNReal.ofReal (2 ^ m * 2 ^ n) * (volume (Metric.ball (0 : Space n) 1))⁻¹ with hD
  have hD0 : D ≠ 0 := mul_ne_zero
    (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
    (ENNReal.inv_ne_zero.2 volume_unit_ball_ne_top)
  have hDt : D ≠ ∞ := ENNReal.mul_ne_top ofReal_ne_top
    (ENNReal.inv_ne_top.2 volume_unit_ball_ne_zero)
  set C₁ := (D * Fintype.card (Fin 2 × (Fin n → Fin 8))) ^ r.toReal⁻¹ with hC₁
  have hC₁t : C₁ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top hDt (natCast_ne_top _))
  refine ⟨ENNReal.ofReal ((2 ^ m) ^ |β|) * C₁, ENNReal.mul_ne_top ofReal_ne_top hC₁t,
    fun F x j t h1 h2 => ?_⟩
  have ht : 0 < t := lt_trans (by positivity) h1
  obtain ⟨e, he⟩ := exists_avg_le (r := r) hr (whitneyRegion_subset_nbr hm h1 h2 (x := x))
    hD0 hDt (fun e => volume_whitneyBox_ne_zero hm _) (fun e => volume_nbr_le hm h1 e) F
  refine ⟨nbr j x e, nbr_generation j x e, mem_near_nbr j x e, ?_⟩
  have hw : t ^ (-β) ≤ (2 ^ m) ^ |β| * height m (nbr j x e) ^ (-β) := by
    have hone : (1 : ℝ) ≤ 2 ^ m := Real.one_le_rpow one_le_two hm.le
    have hh : height m (nbr j x e) = 2 ^ (((nbr j x e).1 : ℝ) * m) := side_rpow m _
    have hsplit : ∀ a : ℝ, (2 : ℝ) ^ m * 2 ^ (a * m) = 2 ^ ((a + 1) * m) := fun a => by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    refine weight_le ht (height_pos m _) hone ?_ ?_
    · rw [hh, hsplit]
      refine h2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      refine mul_le_mul_of_nonneg_right ?_ hm.le
      rcases nbr_generation j x e with h | h <;> rw [h] <;> push_cast <;> linarith
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left h1.le (by positivity))
      rw [hh, hsplit]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right ?_ hm.le)
      rcases nbr_generation j x e with h | h <;> rw [h] <;> push_cast <;> linarith
  calc weighted m β r F t x
      ≤ ENNReal.ofReal ((2 ^ m) ^ |β| * height m (nbr j x e) ^ (-β))
        * (C₁ * avg r volume (whitneyBox m (nbr j x e)) F) := by
        unfold weighted whitneyAvg; gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- **Upper comparison.** The vertical functional is controlled pointwise by the dyadic functional with
dilated cubes. -/
theorem exists_lusin_le [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {q r : ℝ≥0∞} (hq : q ≠ 0)
    (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (F : ℝ × Space n → ℝ≥0∞) (x : Space n),
      lusin m β q r F x ≤ C * sq q (near 5) (coef m β q r F) x := by
  classical
  obtain ⟨C, hC, h⟩ := exists_weighted_le (n := n) hm β hr
  by_cases hqt : q = ∞
  · subst hqt
    refine ⟨C, hC, fun F x => ?_⟩
    rw [lusin, nrm_top]
    refine essSup_le_of_ae_le _ ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))
    obtain ⟨j, h1, h2⟩ := exists_generation hm ht
    obtain ⟨Q, -, hQ, hle⟩ := h F x j t h1 h2
    refine hle.trans ?_
    change _ ≤ C * sq ∞ (near 5) (coef m β ∞ r F) x
    gcongr
    refine le_trans (le_of_eq ?_) (le_sq hq (near 5) (coef m β ∞ r F) hQ)
    simp [coef]
  · have hp := toReal_pos hq hqt
    set s := q.toReal with hs
    set c := C ^ s * ENNReal.ofReal (2 ^ m) with hc
    have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hC) ofReal_ne_top
    refine ⟨(c * 2) ^ s⁻¹, ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top hct ofNat_ne_top), fun F x => ?_⟩
    set U := coef m β q r F with hU
    set a : Cube n → ℝ≥0∞ := fun Q => (near 5 Q).indicator (fun _ => U Q) x ^ s with ha
    set S : ℤ → ℝ≥0∞ := fun j => ∑' Q : Cube n, ((if j = Q.1 then a Q else 0)
      + (if j = Q.1 + 1 then a Q else 0)) with hS
    set T : ℤ → Set ℝ := fun j => Ioc (2 ^ (((j : ℝ) - 1) * m)) (2 ^ ((j : ℝ) * m)) with hT
    have hcover : Ioi (0 : ℝ) ⊆ ⋃ j, T j := fun t ht => by
      obtain ⟨j, h1, h2⟩ := exists_generation hm ht
      exact mem_iUnion.2 ⟨j, h1, h2⟩
    have hcf : ∀ Q, U Q ^ s = ENNReal.ofReal (height m Q) *
        (ENNReal.ofReal (height m Q ^ (-β)) * avg r volume (whitneyBox m Q) F) ^ s := by
      intro Q
      rw [hU, coef, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ hp.ne', rpow_one]
    have hone : ∀ j, ∫⁻ t in T j, weighted m β r F t x ^ s ≤ c * S j := by
      intro j
      have hpos : (0 : ℝ) < 2 ^ ((j : ℝ) * m) := by positivity
      set τ := ENNReal.ofReal (2 ^ ((j : ℝ) * m)) with hτ
      have hτ0 : τ ≠ 0 := by simpa [hτ] using hpos
      have hbd : ∀ t ∈ T j, weighted m β r F t x ^ s ≤ τ⁻¹ * (c * S j) := by
        intro t ht
        obtain ⟨Q, hQj, hQ, hle⟩ := h F x j t ht.1 ht.2
        rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hτ0)
          (Or.inl ofReal_ne_top)]
        have hτQ : τ ≤ ENNReal.ofReal (2 ^ m) * ENNReal.ofReal (height m Q) := by
          rw [← ENNReal.ofReal_mul (by positivity), height, side_rpow, ← Real.rpow_add two_pos]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          rcases hQj with h | h <;> rw [h] <;> push_cast <;> nlinarith
        have haS : a Q ≤ S j := by
          refine le_trans ?_ (ENNReal.le_tsum Q)
          rcases hQj with h | h
          · rw [if_pos h.symm]; exact le_self_add
          · rw [if_pos (show j = Q.1 + 1 by omega)]; exact le_add_self
        calc weighted m β r F t x ^ s * τ
            ≤ (C * (ENNReal.ofReal (height m Q ^ (-β)) * avg r volume (whitneyBox m Q) F)) ^ s
              * (ENNReal.ofReal (2 ^ m) * ENNReal.ofReal (height m Q)) := by gcongr
          _ = c * U Q ^ s := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hcf]; ring
          _ = c * a Q := by simp [ha, hQ]
          _ ≤ _ := by gcongr
      calc ∫⁻ t in T j, weighted m β r F t x ^ s ≤ ∫⁻ _t in T j, τ⁻¹ * (c * S j) :=
            setLIntegral_mono' measurableSet_Ioc hbd
        _ = τ⁻¹ * (c * S j) * volume (T j) := setLIntegral_const _ _
        _ ≤ τ⁻¹ * (c * S j) * τ := by
            gcongr
            rw [hT, Real.volume_Ioc]
            exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
        _ = c * S j * (τ⁻¹ * τ) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hτ0 ofReal_ne_top, mul_one]
    have hsum : ∑' j, S j = 2 * ∑' Q, a Q := by
      rw [hS, ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun Q => ?_
      rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq, two_mul]
    rw [lusin, nrm_of_ne_top hqt, sq, nrm_count hqt,
      ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le)]
    refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hp.le)
    calc ∫⁻ t in Ioi 0, weighted m β r F t x ^ s
        ≤ ∫⁻ t in ⋃ j, T j, weighted m β r F t x ^ s := lintegral_mono_set hcover
      _ ≤ ∑' j, ∫⁻ t in T j, weighted m β r F t x ^ s := lintegral_iUnion_le _ _
      _ ≤ ∑' j, c * S j := ENNReal.tsum_le_tsum hone
      _ = _ := (by rw [ENNReal.tsum_mul_left, hsum, ← mul_assoc] :
          ∑' j, c * S j = c * 2 * ∑' Q, a Q)

/-! ### The lower comparison -/

/-- The dyadic subcubes of generation `n` below `Q`. -/
def sub (Q : Cube n) (e : Fin n → Fin (2 ^ n)) : Cube n :=
  (Q.1 - n, fun i => 2 ^ n * Q.2 i + ((e i : ℕ) : ℤ))

theorem side_sub (Q : Cube n) (e : Fin n → Fin (2 ^ n)) : side (sub Q e) * 2 ^ n = side Q := by
  simp only [side, sub]
  rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; ring

theorem sub_subset (Q : Cube n) (e : Fin n → Fin (2 ^ n)) : carrier (sub Q e) ⊆ carrier Q := by
  intro x hx i
  have h := hx i
  have hs := side_sub Q e
  have hs0 := side_pos (sub Q e)
  have h1 : (((sub Q e).2 i : ℤ) : ℝ) = 2 ^ n * Q.2 i + ((e i : ℕ) : ℝ) := by simp [sub]
  have h2 : ((e i : ℕ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast (e i).2
  have h3 : (0 : ℝ) ≤ ((e i : ℕ) : ℝ) := by positivity
  rw [h1] at h
  rw [← hs]
  constructor
  · refine le_trans ?_ h.1
    have := mul_nonneg hs0.le h3
    linarith
  · refine lt_of_lt_of_le h.2 ?_
    have := mul_le_mul_of_nonneg_left h2 hs0.le
    linarith

theorem exists_mem_sub {Q : Cube n} {x : Space n} (hx : x ∈ carrier Q) :
    ∃ e, x ∈ carrier (sub Q e) := by
  have hs0 : (0 : ℝ) < 2 ^ (Q.1 - n) := by positivity
  have hside : (2 : ℝ) ^ (Q.1 - (n : ℤ)) * 2 ^ n = side Q := side_sub Q fun _ => ⟨0, by positivity⟩
  have hfl : ∀ i, 0 ≤ ⌊x i / 2 ^ (Q.1 - (n : ℤ))⌋ - 2 ^ n * Q.2 i ∧
      ⌊x i / 2 ^ (Q.1 - (n : ℤ))⌋ - 2 ^ n * Q.2 i < 2 ^ n := by
    intro i
    have h := hx i
    rw [← hside] at h
    constructor
    · rw [sub_nonneg, Int.le_floor]; push_cast
      rw [le_div_iff₀ hs0]; linarith [h.1]
    · rw [sub_lt_iff_lt_add, Int.floor_lt]; push_cast
      rw [div_lt_iff₀ hs0]; linarith [h.2]
  refine ⟨fun i => ⟨(⌊x i / 2 ^ (Q.1 - (n : ℤ))⌋ - 2 ^ n * Q.2 i).toNat, by
    have := hfl i
    zify
    rw [Int.toNat_of_nonneg this.1]; exact this.2⟩, ?_⟩
  rw [mem_carrier_iff]
  unfold cubeAt sub
  rw [Prod.ext_iff]
  refine ⟨rfl, funext fun i => ?_⟩
  simp only
  rw [Int.toNat_of_nonneg (hfl i).1]; ring

theorem volume_sub (Q : Cube n) (e : Fin n → Fin (2 ^ n)) :
    volume (carrier Q) = ENNReal.ofReal ((2 ^ n) ^ n) * volume (carrier (sub Q e)) := by
  rw [volume_carrier, volume_carrier, ← ENNReal.ofReal_mul (by positivity), ← side_sub Q e, mul_pow,
    mul_comm]

theorem dist_lt_of_mem_sub [NeZero n] {Q : Cube n} {e : Fin n → Fin (2 ^ n)} {x y : Space n}
    (hx : x ∈ carrier (sub Q e)) (hy : y ∈ carrier (sub Q e)) :
    dist y x ≤ 2 ^ (-(1 / 2) : ℝ) * side Q := by
  have hs0 := side_pos (sub Q e)
  have hs := side_sub Q e
  have hc : ∀ i, dist (y i) (x i) ^ 2 ≤ side (sub Q e) ^ 2 := by
    intro i
    have h1 := hx i
    have h2 := hy i
    rw [Real.dist_eq, sq_abs]
    exact sq_le_sq' (by linarith [h1.2, h2.1]) (by linarith [h1.1, h2.2])
  have hn : (2 * n : ℝ) ≤ (2 ^ n) ^ 2 := by
    have h1 : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt n.lt_two_pow_self
    have h2 : 2 * n ≤ (2 ^ n) ^ 2 := by nlinarith
    exact_mod_cast h2
  have hsq : ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by have := side_pos Q; positivity, ?_⟩
  calc ∑ i, dist (y i) (x i) ^ 2 ≤ ∑ _i : Fin n, side (sub Q e) ^ 2 := Finset.sum_le_sum fun i _ => hc i
    _ = n * side (sub Q e) ^ 2 := by simp
    _ ≤ _ := by
      rw [mul_pow, hsq, ← hs, mul_pow]
      nlinarith [sq_nonneg (side (sub Q e))]

/-- The number `2^{-m/2}`. -/
noncomputable def theta (m : ℝ) : ℝ := 2 ^ (-(1 / 2) * m)

theorem theta_pos (m : ℝ) : 0 < theta m := by unfold theta; positivity

theorem theta_lt_one {m : ℝ} (hm : 0 < m) : theta m < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

theorem theta_sq (m : ℝ) : (2 : ℝ) ^ (-m) = theta m * theta m := by
  rw [theta, ← Real.rpow_add two_pos]; congr 1; ring

/-- The time intervals of the two halves of a Whitney box. -/
noncomputable def timePiece (m : ℝ) (Q : Cube n) (a : Bool) : Set ℝ :=
  if a then Ioc (theta m * height m Q) (height m Q)
  else Ioc (theta m * theta m * height m Q) (theta m * height m Q)

/-- The heights whose Whitney regions contain a given half. -/
noncomputable def timeObs (m : ℝ) (Q : Cube n) (a : Bool) : Set ℝ :=
  if a then Ioo (height m Q) ((theta m)⁻¹ * height m Q) else Ioo (theta m * height m Q) (height m Q)

/-- The heights which are used for the lower bound at a cube. -/
noncomputable def window (m : ℝ) (j : ℤ) : Set ℝ :=
  Ioo (theta m * 2 ^ ((j : ℝ) * m)) ((theta m)⁻¹ * 2 ^ ((j : ℝ) * m))

theorem timeObs_subset {m : ℝ} (hm : 0 < m) (Q : Cube n) (a : Bool) :
    timeObs m Q a ⊆ window m Q.1 := by
  have h1 := theta_lt_one hm
  have h0 := theta_pos m
  have h2 := height_pos m Q
  have h3 : height m Q = 2 ^ ((Q.1 : ℝ) * m) := side_rpow m Q
  have h4 : 1 < (theta m)⁻¹ := (one_lt_inv₀ h0).2 h1
  unfold timeObs window
  rw [← h3]
  cases a
  · exact Ioo_subset_Ioo_right (by nlinarith)
  · exact Ioo_subset_Ioo_left (by nlinarith)

theorem window_disjoint {m : ℝ} (hm : 0 < m) :
    Pairwise (Function.onFun Disjoint (window m)) := by
  have key : ∀ j k : ℤ, j < k → Disjoint (window m j) (window m k) := by
    intro j k hjk
    refine Set.disjoint_left.2 fun t h1 h2 => ?_
    have h3 : (theta m)⁻¹ * 2 ^ ((j : ℝ) * m) ≤ theta m * 2 ^ ((k : ℝ) * m) := by
      have : (theta m)⁻¹ = 2 ^ ((1 / 2) * m) := by
        rw [theta, ← Real.rpow_neg zero_le_two]; congr 1; ring
      rw [this, theta, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      nlinarith
    exact absurd (h1.2.trans_le h3) (not_lt.2 h2.1.le)
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h
  · exact (key k j h).symm

theorem window_subset (m : ℝ) (j : ℤ) : window m j ⊆ Ioi 0 := fun _ ht =>
  lt_trans (mul_pos (theta_pos m) (by positivity)) ht.1

theorem piece_subset_region [NeZero n] {m : ℝ} (hm : 0 < m) {Q : Cube n} {a : Bool}
    {e : Fin n → Fin (2 ^ n)} {t : ℝ} (ht : t ∈ timeObs m Q a) {x : Space n}
    (hx : x ∈ carrier (sub Q e)) :
    timePiece m Q a ×ˢ carrier (sub Q e) ⊆ whitneyRegion m t x := by
  have h1 := theta_lt_one hm
  have h0 := theta_pos m
  have h2 := height_pos m Q
  have htw := timeObs_subset hm Q a ht
  have hrad : dist x x ≤ 0 := by simp
  have h3 : (2 : ℝ) ^ (-(1 / 2) : ℝ) * side Q < t ^ m⁻¹ := by
    have h4 : (2 : ℝ) ^ (((Q.1 : ℝ) - 1 / 2) * m) < t := by
      refine lt_of_le_of_lt (le_of_eq ?_) htw.1
      rw [theta, ← Real.rpow_add two_pos]; congr 1; ring
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_radius hm h4)
    rw [side, ← Real.rpow_intCast, ← Real.rpow_add two_pos]; congr 1; ring
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  refine ⟨?_, lt_of_le_of_lt (dist_lt_of_mem_sub hx hy) h3⟩
  rw [theta_sq]
  simp only at hs
  cases a
  · simp only [timePiece, timeObs, Bool.false_eq_true, if_false] at hs ht
    exact ⟨lt_of_le_of_lt (by have := ht.2; nlinarith [mul_pos h0 h0]) hs.1, hs.2.trans_lt ht.1⟩
  · simp only [timePiece, timeObs, if_true] at hs ht
    refine ⟨lt_of_le_of_lt ?_ hs.1, hs.2.trans_lt ht.1⟩
    have h5 : theta m * t ≤ height m Q := by
      have := (mul_lt_mul_of_pos_left ht.2 h0).le
      rwa [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at this
    nlinarith

theorem box_subset_pieces (m : ℝ) (Q : Cube n) :
    whitneyBox m Q ⊆ ⋃ i : Bool × (Fin n → Fin (2 ^ n)), timePiece m Q i.1 ×ˢ carrier (sub Q i.2) := by
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  obtain ⟨e, he⟩ := exists_mem_sub hy
  rw [theta_sq] at hs
  by_cases h : s ≤ theta m * height m Q
  · exact mem_iUnion.2 ⟨(false, e), ⟨by simpa [timePiece] using ⟨hs.1, h⟩, he⟩⟩
  · exact mem_iUnion.2 ⟨(true, e), ⟨by simpa [timePiece] using ⟨not_le.1 h, hs.2⟩, he⟩⟩

theorem piece_subset_box {m : ℝ} (hm : 0 < m) (Q : Cube n) (a : Bool) (e : Fin n → Fin (2 ^ n)) :
    timePiece m Q a ×ˢ carrier (sub Q e) ⊆ whitneyBox m Q := by
  have h1 := theta_lt_one hm
  have h0 := theta_pos m
  have h2 := height_pos m Q
  refine prod_mono ?_ (sub_subset Q e)
  rw [theta_sq]
  change _ ⊆ Ioc (theta m * theta m * height m Q) (height m Q)
  cases a
  · simp only [timePiece, Bool.false_eq_true, if_false]
    exact Ioc_subset_Ioc_right (by nlinarith)
  · simp only [timePiece, if_true]
    exact Ioc_subset_Ioc_left (by nlinarith [mul_pos h0 h2])

theorem volume_piece_ge {m : ℝ} (hm : 0 < m) (Q : Cube n) (a : Bool) (e : Fin n → Fin (2 ^ n)) :
    ENNReal.ofReal (theta m * (1 - theta m) * height m Q) * volume (carrier (sub Q e))
      ≤ volume (timePiece m Q a ×ˢ carrier (sub Q e)) := by
  have h1 := sub_pos.2 (theta_lt_one hm)
  have h0 := theta_pos m
  have h2 := height_pos m Q
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  gcongr
  cases a
  · simp only [timePiece, Bool.false_eq_true, if_false, Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · simp only [timePiece, if_true, Real.volume_Ioc]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_pos (mul_pos h1 h2) h1]

theorem volume_timeObs_ge {m : ℝ} (hm : 0 < m) (Q : Cube n) (a : Bool) :
    ENNReal.ofReal ((1 - theta m) * height m Q) ≤ volume (timeObs m Q a) := by
  have h1 := sub_pos.2 (theta_lt_one hm)
  have h0 := theta_pos m
  have h2 := height_pos m Q
  cases a
  · simp only [timeObs, Bool.false_eq_true, if_false, Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · simp only [timeObs, if_true, Real.volume_Ioo]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 - theta m ≤ (theta m)⁻¹ - 1 := by
      have : (theta m)⁻¹ - 1 = (theta m)⁻¹ * (1 - theta m) := by field_simp
      rw [this]
      exact le_mul_of_one_le_left h1.le ((one_le_inv₀ h0).2 (by linarith))
    nlinarith

theorem volume_region_le [NeZero n] {m : ℝ} (hm : 0 < m) (Q : Cube n) (a : Bool)
    (e : Fin n → Fin (2 ^ n)) {t : ℝ} (ht : t ∈ timeObs m Q a) (x : Space n) :
    volume (whitneyRegion m t x) ≤ ENNReal.ofReal ((theta m)⁻¹ * (theta m * (1 - theta m))⁻¹
        * 2 ^ n * (2 ^ n) ^ n) * volume (Metric.ball (0 : Space n) 1)
      * volume (timePiece m Q a ×ˢ carrier (sub Q e)) := by
  have h1 := sub_pos.2 (theta_lt_one hm)
  have h0 := theta_pos m
  have h2 := height_pos m Q
  have hs := side_pos Q
  have htw := timeObs_subset hm Q a ht
  have ht0 : 0 < t := window_subset m Q.1 htw
  have h3 : t ≤ (theta m)⁻¹ * height m Q := by
    have := htw.2.le
    rwa [show (2 : ℝ) ^ ((Q.1 : ℝ) * m) = height m Q from (side_rpow m Q).symm] at this
  have h4 : t ^ m⁻¹ ≤ 2 * side Q := by
    have : t ≤ 2 ^ (((Q.1 : ℝ) + 1) * m) := by
      refine htw.2.le.trans ?_
      rw [theta, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    refine (radius_le hm ht0 this).trans (le_of_eq ?_)
    rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_intCast, side, mul_comm]
  have h5 : (1 - 2 ^ (-m)) * t ≤ (theta m)⁻¹ * height m Q := by
    have : (0 : ℝ) < 2 ^ (-m) := by positivity
    nlinarith
  rw [volume_whitneyRegion m ht0.le]
  calc ENNReal.ofReal ((1 - 2 ^ (-m)) * t) * (ENNReal.ofReal ((t ^ m⁻¹) ^ n)
        * volume (Metric.ball (0 : Space n) 1))
      ≤ ENNReal.ofReal ((theta m)⁻¹ * height m Q) * (ENNReal.ofReal ((2 * side Q) ^ n)
        * volume (Metric.ball (0 : Space n) 1)) := by gcongr
    _ = ENNReal.ofReal ((theta m)⁻¹ * (theta m * (1 - theta m))⁻¹ * 2 ^ n * (2 ^ n) ^ n)
        * volume (Metric.ball (0 : Space n) 1) *
        (ENNReal.ofReal (theta m * (1 - theta m) * height m Q) * volume (carrier (sub Q e))) := by
        rw [volume_carrier]
        have : ENNReal.ofReal ((theta m)⁻¹ * height m Q) * ENNReal.ofReal ((2 * side Q) ^ n)
            = ENNReal.ofReal ((theta m)⁻¹ * (theta m * (1 - theta m))⁻¹ * 2 ^ n * (2 ^ n) ^ n)
              * (ENNReal.ofReal (theta m * (1 - theta m) * height m Q)
                * ENNReal.ofReal (side (sub Q e) ^ n)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← side_sub Q e, mul_pow, mul_pow]
          field_simp
        calc _ = ENNReal.ofReal ((theta m)⁻¹ * height m Q) * ENNReal.ofReal ((2 * side Q) ^ n)
              * volume (Metric.ball (0 : Space n) 1) := by ring
          _ = _ := by rw [this]; ring
    _ ≤ _ := by gcongr; exact volume_piece_ge hm Q a e

/-- For every cube there is a dyadic subcube of comparable size over which the vertical functional
controls the average over the Whitney box. -/
theorem exists_coef_le [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {q r : ℝ≥0∞} (hq : q ≠ 0)
    (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (F : ℝ × Space n → ℝ≥0∞) (Q : Cube n), ∃ e, ∀ x ∈ carrier (sub Q e),
      coef m β q r F Q ≤ C * nrm q (volume.restrict (window m Q.1)) fun t => weighted m β r F t x := by
  have h1 := sub_pos.2 (theta_lt_one hm)
  have h0 := theta_pos m
  set N : ℝ≥0∞ := ((Fintype.card (Bool × (Fin n → Fin (2 ^ n))) : ℕ) : ℝ≥0∞) with hN
  set D := ENNReal.ofReal ((theta m)⁻¹ * (theta m * (1 - theta m))⁻¹ * 2 ^ n * (2 ^ n) ^ n)
    * volume (Metric.ball (0 : Space n) 1) with hD
  have hD0 : D ≠ 0 := mul_ne_zero
    (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) volume_unit_ball_ne_zero
  have hDt : D ≠ ∞ := ENNReal.mul_ne_top ofReal_ne_top volume_unit_ball_ne_top
  set C₁ := (1 * N) ^ r.toReal⁻¹ * D ^ r.toReal⁻¹ with hC₁
  have hC₁t : C₁ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top one_ne_top (natCast_ne_top _)))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hDt)
  set C₂ := ENNReal.ofReal ((theta m)⁻¹ ^ |β|) * C₁ with hC₂
  have hC₂t : C₂ ≠ ∞ := ENNReal.mul_ne_top ofReal_ne_top hC₁t
  set C₃ := ENNReal.ofReal (1 - theta m)⁻¹ ^ q.toReal⁻¹ with hC₃
  have hC₃t : C₃ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ofReal_ne_top
  refine ⟨C₃ * C₂, ENNReal.mul_ne_top hC₃t hC₂t, fun F Q => ?_⟩
  have h2 := height_pos m Q
  have hpv : ∀ i : Bool × (Fin n → Fin (2 ^ n)),
      volume (timePiece m Q i.1 ×ˢ carrier (sub Q i.2)) ≠ 0 := fun i => by
    refine ne_of_gt (lt_of_lt_of_le ?_ (volume_piece_ge hm Q i.1 i.2))
    refine ENNReal.mul_pos ?_ (volume_carrier_ne_zero _)
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨⟨a, e⟩, hae⟩ := exists_avg_le (r := r) hr (box_subset_pieces m Q) one_ne_zero one_ne_top
    hpv (fun i => by rw [one_mul]; exact measure_mono (piece_subset_box hm Q i.1 i.2)) F
  refine ⟨e, fun x hx => ?_⟩
  set c := ENNReal.ofReal (height m Q ^ (-β)) * avg r volume (whitneyBox m Q) F with hc
  have hlow : ∀ t ∈ timeObs m Q a, c ≤ C₂ * weighted m β r F t x := by
    intro t ht
    have htw := timeObs_subset hm Q a ht
    have ht0 : 0 < t := window_subset m Q.1 htw
    rw [window, show (2 : ℝ) ^ ((Q.1 : ℝ) * m) = height m Q from (side_rpow m Q).symm] at htw
    have h3 := avg_le_of_subset (r := r) hr (piece_subset_region hm ht hx) hD0 hDt
      (volume_whitneyRegion_ne_zero hm ht0 x) (volume_region_le hm Q a e ht x) F
    have hw : height m Q ^ (-β) ≤ (theta m)⁻¹ ^ |β| * t ^ (-β) := by
      refine weight_le h2 ht0 ((one_le_inv₀ h0).2 (theta_lt_one hm).le) ?_ htw.2.le
      rw [← div_eq_inv_mul, le_div_iff₀ h0, mul_comm]; exact htw.1.le
    calc c ≤ ENNReal.ofReal ((theta m)⁻¹ ^ |β| * t ^ (-β)) * ((1 * N) ^ r.toReal⁻¹ *
          (D ^ r.toReal⁻¹ * avg r volume (whitneyRegion m t x) F)) := by
          rw [hc]; gcongr; exact hae.trans (by gcongr)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), weighted, whitneyAvg, hC₂, hC₁]; ring
  have hobs := volume_timeObs_ge hm Q a
  have hobs0 : volume (timeObs m Q a) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ hobs)
    simp only [ENNReal.ofReal_pos]; positivity
  have hmeas : MeasurableSet (timeObs m Q a) := by
    unfold timeObs; split_ifs <;> exact measurableSet_Ioo
  have h4 := le_nrm_of_le hq hmeas hobs0 hlow
  rw [nrm_const_mul hq hC₂t] at h4
  have h5 : ENNReal.ofReal (height m Q) ^ q.toReal⁻¹ ≤ C₃ * volume (timeObs m Q a) ^ q.toReal⁻¹ := by
    rw [hC₃, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    gcongr
    calc ENNReal.ofReal (height m Q)
        = ENNReal.ofReal (1 - theta m)⁻¹ * ENNReal.ofReal ((1 - theta m) * height m Q) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ _ := by gcongr
  calc coef m β q r F Q = ENNReal.ofReal (height m Q) ^ q.toReal⁻¹ * c := rfl
    _ ≤ C₃ * volume (timeObs m Q a) ^ q.toReal⁻¹ * c := by gcongr
    _ = C₃ * (c * volume (timeObs m Q a) ^ q.toReal⁻¹) := by ring
    _ ≤ C₃ * (C₂ * nrm q (volume.restrict (timeObs m Q a)) fun t => weighted m β r F t x) := by
        gcongr
    _ ≤ C₃ * (C₂ * nrm q (volume.restrict (window m Q.1)) fun t => weighted m β r F t x) := by
        gcongr
        exact nrm_mono_measure (Measure.restrict_mono_set _ (timeObs_subset hm Q a)) _
    _ = _ := by ring

/-- **Lower comparison.** The dyadic functional with suitable subcubes is controlled pointwise by the
vertical functional. -/
theorem exists_sq_le [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {q r : ℝ≥0∞} (hq : q ≠ 0)
    (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ F : ℝ × Space n → ℝ≥0∞, ∃ e : Cube n → Fin n → Fin (2 ^ n),
      ∀ x, sq q (fun Q => carrier (sub Q (e Q))) (coef m β q r F) x ≤ C * lusin m β q r F x := by
  classical
  obtain ⟨C, hC, h⟩ := exists_coef_le (n := n) hm β hq hr
  refine ⟨C, hC, fun F => ?_⟩
  choose e he using h F
  refine ⟨e, fun x => ?_⟩
  set g := fun t => weighted m β r F t x with hg
  have hwin : ∀ j, nrm q (volume.restrict (window m j)) g ≤ lusin m β q r F x := fun j =>
    nrm_mono_measure (Measure.restrict_mono_set _ (window_subset m j)) _
  by_cases hqt : q = ∞
  · subst hqt
    rw [sq, nrm_count_top]
    refine iSup_le fun Q => ?_
    by_cases hx : x ∈ carrier (sub Q (e Q))
    · rw [indicator_of_mem hx]
      exact (he Q x hx).trans (by gcongr; exact hwin _)
    · simp [hx]
  · have hp := toReal_pos hq hqt
    set s := q.toReal with hs
    rw [sq, nrm_count hqt, ENNReal.rpow_inv_le_iff hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le, lusin,
      nrm_rpow hq hqt]
    have hinj : Function.Injective fun j : ℤ => cubeAt j x := fun j k h => congrArg Prod.fst h
    calc ∑' Q, (carrier (sub Q (e Q))).indicator (fun _ => coef m β q r F Q) x ^ s
        ≤ ∑' Q : Cube n, (carrier Q).indicator
            (fun _ => C ^ s * ∫⁻ t in window m Q.1, g t ^ s) x := by
          refine ENNReal.tsum_le_tsum fun Q => ?_
          by_cases hx : x ∈ carrier (sub Q (e Q))
          · rw [indicator_of_mem hx, indicator_of_mem (sub_subset _ _ hx), ← nrm_rpow hq hqt,
              ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
            exact ENNReal.rpow_le_rpow (he Q x hx) hp.le
          · simp [hx, hp]
      _ = ∑' j : ℤ, C ^ s * ∫⁻ t in window m j, g t ^ s := by
          rw [← hinj.tsum_eq]
          · refine tsum_congr fun j => ?_
            rw [indicator_of_mem (mem_cubeAt j x)]; rfl
          · intro Q hQ
            have : x ∈ carrier Q := by
              by_contra hcon
              exact hQ (indicator_of_notMem hcon _)
            exact ⟨Q.1, (mem_carrier_iff Q x).1 this⟩
      _ = C ^ s * ∫⁻ t in ⋃ j, window m j, g t ^ s := by
          rw [ENNReal.tsum_mul_left, lintegral_iUnion (s := window m) (fun j => measurableSet_Ioo)
            (window_disjoint hm)]
      _ ≤ _ := by
          gcongr
          exact iUnion_subset (window_subset m)

/-- **Discrete characterisation.** For `0 < p ≤ q ≤ ∞` and every `K ≥ 1` the dyadic functional with
the dilated cubes is controlled by the quasi-norm of the tent space. -/
theorem exists_dyadic_le_tentNorm [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    {q r : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hr : r ≠ 0) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ F : ℝ × Space n → ℝ≥0∞,
      nrm (ENNReal.ofReal p) volume (sq q (near K) (coef m β q r F))
        ≤ C * tentNorm m β (ENNReal.ofReal p) q r F := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hq : q ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpq) bot_le)
  have hA0 : ENNReal.ofReal ((2 ^ n) ^ n) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨C₁, hC₁, h1⟩ := aperture_change (n := n) hp hpq hK hA0 ofReal_ne_top
  obtain ⟨C₂, hC₂, h2⟩ := exists_sq_le (n := n) hm β hq hr
  refine ⟨C₁ ^ p⁻¹ * C₂, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₁) hC₂, fun F => ?_⟩
  obtain ⟨e, he⟩ := h2 F
  have h3 := h1 (coef m β q r F) (fun Q => carrier (sub Q (e Q)))
    (fun Q => measurableSet_carrier _) (fun Q => sub_subset _ _) (fun Q => (volume_sub Q (e Q)).le)
  rw [tentNorm, mul_assoc, ← nrm_const_mul hp' hC₂]
  refine le_trans ?_ (mul_le_mul_right (nrm_mono he) (C₁ ^ p⁻¹))
  rw [nrm_of_ne_top ofReal_ne_top, nrm_of_ne_top ofReal_ne_top, toReal_ofReal hp.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  gcongr

/-- **Discrete characterisation**, for `0 < p ≤ q ≤ ∞` and the undilated cubes. -/
theorem tentNorm_equiv_dyadic [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    {q r : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hr : r ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ F : ℝ × Space n → ℝ≥0∞,
      nrm (ENNReal.ofReal p) volume (sq q carrier (coef m β q r F))
          ≤ C * tentNorm m β (ENNReal.ofReal p) q r F ∧
        tentNorm m β (ENNReal.ofReal p) q r F
          ≤ C * nrm (ENNReal.ofReal p) volume (sq q carrier (coef m β q r F)) := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hq : q ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpq) bot_le)
  obtain ⟨C₁, hC₁, h1⟩ := exists_dyadic_le_tentNorm (n := n) hm β hp hpq hr zero_le_one
  obtain ⟨C₂, hC₂, h2⟩ := exists_lusin_le (n := n) hm β hq hr
  obtain ⟨C₃, hC₃, h3⟩ := aperture_change (n := n) hp hpq (K := 5) (by norm_num) one_ne_zero
    one_ne_top
  have hC₃' : C₃ ^ p⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₃
  refine ⟨C₁ + C₂ * C₃ ^ p⁻¹, ENNReal.add_ne_top.2 ⟨hC₁, ENNReal.mul_ne_top hC₂ hC₃'⟩,
    fun F => ⟨?_, ?_⟩⟩
  · refine (nrm_mono fun x => sq_mono fun Q hx _ => ⟨carrier_subset_near Q hx, le_rfl⟩).trans
      ((h1 F).trans ?_)
    gcongr; exact le_self_add
  · calc tentNorm m β (ENNReal.ofReal p) q r F
        ≤ C₂ * nrm (ENNReal.ofReal p) volume (sq q (near 5) (coef m β q r F)) := by
          rw [← nrm_const_mul hp' hC₂]; exact nrm_mono (h2 F)
      _ ≤ C₂ * (C₃ ^ p⁻¹ * nrm (ENNReal.ofReal p) volume (sq q carrier (coef m β q r F))) := by
          gcongr
          rw [nrm_of_ne_top ofReal_ne_top, nrm_of_ne_top ofReal_ne_top, toReal_ofReal hp.le,
            ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          gcongr
          exact h3 _ carrier measurableSet_carrier (fun Q => le_rfl) (fun Q => (one_mul _).ge)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_add_self

end WhitneyTentSpaces
