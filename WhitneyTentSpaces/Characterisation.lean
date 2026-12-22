import WhitneyTentSpaces.Decomposition

/-! # The atomic characterisation -/

open MeasureTheory ENNReal Set Filter Topology

namespace WhitneyTentSpaces

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- Atomic decomposition into a sequence of atoms with size condition in `L^s`, `0 < s ≤ ∞`. -/
theorem atomic_decomposition_seq [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    {q r s : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × Space n → E, MemTent m β (ENNReal.ofReal p) q r f →
      ∃ (l : ℕ → 𝕜) (a : ℕ → ℝ × Space n → E),
        (∀ i, IsAtom m β p q r s (a i)) ∧
        (∀ᵐ z ∂volume.restrict (halfSpace n), HasSum (fun i => l i • a i z) (f z)) ∧
        (∑' i, ‖l i‖ₑ ^ p) ^ p⁻¹ ≤ C * tentNormOf m β (ENNReal.ofReal p) q r f := by
  have hq : q ≠ 0 := fun h => (by simpa using hp : ENNReal.ofReal p ≠ 0)
    (le_antisymm (h ▸ hpq) bot_le)
  obtain ⟨C, hC, h⟩ := atomic_decomposition (n := n) (E := E) (𝕜 := 𝕜) hm β hp hpq hr
  haveI : Infinite (ℤ × Cube n) := inferInstance
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℤ × Cube n) := nonempty_equiv_of_countable
  set κ : ℝ := ((3 : ℝ) ^ n) ^ s.toReal⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ' : ((κ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hκ0.ne'
  refine ⟨‖((κ : ℝ) : 𝕜)‖ₑ * C, ENNReal.mul_ne_top enorm_ne_top hC, fun f hf => ?_⟩
  obtain ⟨l, a, ha, hsum, -, hl, -⟩ := h f hf
  refine ⟨fun i => ((κ : ℝ) : 𝕜) * l (e i), fun i z => ((κ : ℝ) : 𝕜)⁻¹ • a (e i) z,
    fun i => (ha (e i)).of_top hm hq hr hs, ?_, ?_⟩
  · filter_upwards [hsum] with z hz
    have := e.hasSum_iff.2 hz
    refine this.congr_fun fun i => ?_
    simp only [Function.comp_apply]
    rw [smul_smul, mul_comm ((κ : ℝ) : 𝕜), mul_assoc, mul_inv_cancel₀ hκ', mul_one]
  · simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp.ne', rpow_one, e.tsum_eq fun i => ‖l i‖ₑ ^ p, mul_assoc]
    gcongr

variable (𝕜) in
/-- The atomic quasi-norm: the infimum of `(∑ |λ_i|^p)^{1/p}` over all representations `f = ∑ λ_i a_i`,
almost everywhere in the half-space, with atoms `a_i`. It is `∞` if there is no representation. -/
noncomputable def atomicNorm (m β p : ℝ) (q r s : ℝ≥0∞) (f : ℝ × Space n → E) : ℝ≥0∞ :=
  ⨅ (l : ℕ → 𝕜) (a : ℕ → ℝ × Space n → E) (_ : ∀ i, IsAtom m β p q r s (a i))
    (_ : ∀ᵐ z ∂volume.restrict (halfSpace n), HasSum (fun i => l i • a i z) (f z)),
    (∑' i, ‖l i‖ₑ ^ p) ^ p⁻¹

/-- **Atomic characterisation.** For `0 < p ≤ min(1, q, r)`, `q, r ≤ ∞` and `p ≤ s ≤ ∞` the quasi-norm of
`T^{p,q,r}_β` is equivalent to the atomic quasi-norm. -/
theorem tentNorm_equiv_atomicNorm [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {q r s : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hpr : ENNReal.ofReal p ≤ r)
    (hs : ENNReal.ofReal p ≤ s) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × Space n → E,
      AEStronglyMeasurable f (volume.restrict (halfSpace n)) →
      tentNormOf m β (ENNReal.ofReal p) q r f ≤ C * atomicNorm 𝕜 m β p q r s f ∧
      atomicNorm 𝕜 m β p q r s f ≤ C * tentNormOf m β (ENNReal.ofReal p) q r f := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hr : r ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpr) bot_le)
  have hs0 : s ≠ 0 := fun h => hp' (le_antisymm (h ▸ hs) bot_le)
  have hle : s.toReal⁻¹ ≤ p⁻¹ := by
    by_cases hst : s = ∞
    · simp [hst, hp.le]
    · refine inv_anti₀ hp ?_
      rw [← toReal_ofReal hp.le]; exact toReal_mono hst hs
  obtain ⟨C, hC, h⟩ := atomic_decomposition_seq (n := n) (E := E) (𝕜 := 𝕜) hm β hp hpq hr hs0
  set c : ℝ≥0∞ := (3 ^ n) ^ (p⁻¹ - s.toReal⁻¹) with hc
  have hct : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hle) (by finiteness)
  have hc0 : c ≠ 0 := (ENNReal.rpow_pos (by positivity) (by finiteness)).ne'
  refine ⟨c + C, ENNReal.add_ne_top.2 ⟨hct, hC⟩, fun f hf => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_left (le_self_add : c ≤ c + C) _)
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct), atomicNorm]
    refine le_iInf fun l => le_iInf fun a => le_iInf fun ha => le_iInf fun hsum => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct), mul_comm]
    exact synthesis hm hp hp1 hpq hpr hs ha hsum
  · by_cases hfin : tentNormOf m β (ENNReal.ofReal p) q r f = ∞
    · rw [hfin, ENNReal.mul_top (by simp [hc0])]; exact le_top
    obtain ⟨l, a, ha, hsum, hl⟩ := h f ⟨hf, hfin⟩
    have h5 : atomicNorm 𝕜 m β p q r s f ≤ (∑' i, ‖l i‖ₑ ^ p) ^ p⁻¹ := by
      unfold atomicNorm
      exact iInf_le_of_le l (iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le hsum le_rfl)))
    refine h5.trans (hl.trans ?_)
    gcongr
    exact le_add_self

/-- A measurable function belongs to the tent space if and only if it has an atomic representation
with coefficients in `ℓ^p`. -/
theorem memTent_iff_atomic [NeZero n] {m : ℝ} (hm : 0 < m) (β : ℝ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {q r s : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hpr : ENNReal.ofReal p ≤ r)
    (hs : ENNReal.ofReal p ≤ s) (f : ℝ × Space n → E) :
    MemTent m β (ENNReal.ofReal p) q r f ↔
      ∃ (l : ℕ → 𝕜) (a : ℕ → ℝ × Space n → E), (∀ i, IsAtom m β p q r s (a i)) ∧
        (∀ᵐ z ∂volume.restrict (halfSpace n), HasSum (fun i => l i • a i z) (f z)) ∧
        ∑' i, ‖l i‖ₑ ^ p ≠ ∞ := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hr : r ≠ 0 := fun h => hp' (le_antisymm (h ▸ hpr) bot_le)
  have hs0 : s ≠ 0 := fun h => hp' (le_antisymm (h ▸ hs) bot_le)
  constructor
  · intro hf
    obtain ⟨C, hC, h⟩ := atomic_decomposition_seq (n := n) (E := E) (𝕜 := 𝕜) hm β hp hpq hr hs0
    obtain ⟨l, a, ha, hsum, hl⟩ := h f hf
    refine ⟨l, a, ha, hsum, fun ht => ?_⟩
    rw [ht, ENNReal.top_rpow_of_pos (by positivity)] at hl
    exact ENNReal.mul_ne_top hC hf.2 (top_le_iff.1 hl)
  · rintro ⟨l, a, ha, hsum, hl⟩
    exact synthesis_memTent hm hp hp1 hpq hpr hs hl ha hsum

end WhitneyTentSpaces
