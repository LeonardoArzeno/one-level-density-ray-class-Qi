import Mathlib.Tactic

/-!
# Formal Certification for One-Level Density with Extended Support
# and Non-Vanishing Beyond 50% for Ray Class L-Functions over Q(i)

Companion Lean 4 formalization to:
  "One-Level Density with Extended Support and Non-Vanishing Beyond 50%
   for Ray Class L-Functions over Q(i)"

We formally certify, with zero `sorry`, zero warnings, and standard axioms only:
1. **Heath-Brown's Combinatorial Trichotomy** (`combinatorial_trichotomy`) for every
   finite collection of nonnegative reals summing to `1`: every decomposition falls into
   Type `d_1`, Type `d_2`, or Type `II`.
2. **Exact Spectral Equivalence** (`watt_dpr_spectral_equivalence`): Watt's Theorem 10
   bound over `Z[i]` matches the Drappeau-Pratt-Radziwill Proposition 3.1 kernel
   identically in both the regular and exceptional spectra (for arbitrary spectral gap `v`).
3. **Complete Admissible Exponent Certificates** (`exponents_blomer_brumley`,
   `exponents_kim_shahidi`, `exponents_selberg`): for every `0 < w < w_max`, explicit
   parameters `(λ, δ, σ, ρ)` simultaneously satisfy all Type `d_1`, Type `d_2`, Type `II`,
   large-sieve, and combinatorial-trichotomy inequalities:
     - Blomer-Brumley (`θ = 7/64`): `w_max = 50/1093`, GRH non-vanishing `≥ 1143/2236 > 0.51118`
     - Kim-Shahidi    (`θ = 1/9`):  `w_max = 14/307`,  GRH non-vanishing `≥ 321/628   > 0.51114`
     - Selberg Conj.  (`θ = 0`):    `w_max = 2/41`,    GRH non-vanishing `≥ 43/84     > 0.51190`
4. **GRH Non-Vanishing Bounds** (`grh_nonvanishing_certificates`): exact rational values
   of `1 - 1 / (2 + w_max)` and strict inequalities above `1/2` and `0.5111`.
-/

namespace OneLevelDensityQi

/-! ## Section 1: Heath-Brown Combinatorial Trichotomy (Arbitrary Finite J) -/

/-- Auxiliary greedy subset lemma: if `0 ≤ σ`, every element of a finite set `A` has
weight `< σ`, and the total weight on `A` exceeds `σ`, then there exists a subset
`S ⊆ A` with `σ < ∑_{j ∈ S} t j ≤ 2 * σ`. -/
lemma exists_greedy_subset {α : Type*} [DecidableEq α] (A : Finset α) (t : α → ℝ) (σ : ℝ)
    (hσ : 0 ≤ σ)
    (hsmall : ∀ a ∈ A, t a < σ)
    (hsum : σ < ∑ a ∈ A, t a) :
    ∃ S ⊆ A, σ < ∑ a ∈ S, t a ∧ ∑ a ∈ S, t a ≤ 2 * σ := by
  induction A using Finset.induction_on with
  | empty =>
    simp at hsum
    linarith
  | insert x s hx ih =>
    rw [Finset.sum_insert hx] at hsum
    by_cases hs : σ < ∑ a ∈ s, t a
    · obtain ⟨S, hSs, h1, h2⟩ :=
        ih (fun a ha => hsmall a (Finset.mem_insert_of_mem ha)) hs
      exact ⟨S, hSs.trans (Finset.subset_insert x s), h1, h2⟩
    · push Not at hs
      refine ⟨insert x s, Finset.Subset.rfl, ?_, ?_⟩
      · rw [Finset.sum_insert hx]
        exact hsum
      · rw [Finset.sum_insert hx]
        have hxlt : t x < σ := hsmall x (Finset.mem_insert_self x s)
        linarith

/-- **Heath-Brown Combinatorial Trichotomy (Lemma 4.1):**
Let `t : Fin J → ℝ` satisfy `0 ≤ t j` and `∑ j, t j = 1`, and let `λ, σ, δ ≥ 0` satisfy
`δ < 1/12`, `σ ≤ 1/6 - δ/2`, and `2*λ + σ < 1/3`. Then at least one of the following holds:
  - (Type `d_1`) There exists `j` with `t j ≥ 1/3 + λ`.
  - (Type `d_2`) Exactly three indices `M = {j | 1/3 - δ < t j}` have cardinality `3`,
    all satisfy `t j < 1/3 + λ`, and the remaining indices sum to `< σ`.
  - (Type `II`) There exists a subset `S` with `σ ≤ ∑_{j ∈ S} t j ≤ 1/3 - δ`. -/
theorem combinatorial_trichotomy {J : ℕ} (t : Fin J → ℝ) (lam σ δ : ℝ)
    (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∑ j, t j = 1)
    (hσ0 : 0 ≤ σ) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 12)
    (hσ : σ ≤ 1 / 6 - δ / 2) (hlam : 2 * lam + σ < 1 / 3) :
    (∃ j, 1 / 3 + lam ≤ t j) ∨
    (∃ S : Finset (Fin J), σ ≤ ∑ j ∈ S, t j ∧ ∑ j ∈ S, t j ≤ 1 / 3 - δ) ∨
    ((Finset.univ.filter (fun j => 1 / 3 - δ < t j)).card = 3 ∧
      (∀ j ∈ Finset.univ.filter (fun j => 1 / 3 - δ < t j), t j < 1 / 3 + lam) ∧
      (∑ j ∈ Finset.univ.filter (fun j => ¬(1 / 3 - δ < t j)), t j) < σ) := by
  by_cases h1 : ∃ j, 1 / 3 + lam ≤ t j
  · exact Or.inl h1
  by_cases h2 : ∃ S : Finset (Fin J), σ ≤ ∑ j ∈ S, t j ∧ ∑ j ∈ S, t j ≤ 1 / 3 - δ
  · exact Or.inr (Or.inl h2)
  right; right
  push Not at h1 h2
  set M := Finset.univ.filter (fun j => 1 / 3 - δ < t j)
  set A := Finset.univ.filter (fun j => ¬(1 / 3 - δ < t j))
  have hdisj : Disjoint M A := Finset.disjoint_filter.2 (fun _ _ hM hA => hA hM)
  have hunion : M ∪ A = Finset.univ := by
    ext j; simp only [M, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hsplit : (∑ j ∈ M, t j) + (∑ j ∈ A, t j) = 1 := by
    rw [← Finset.sum_union hdisj, hunion, ht1]
  have hAsmall : ∀ a ∈ A, t a < σ := by
    intro a ha
    have hle : t a ≤ 1 / 3 - δ := by
      simp [A] at ha; linarith
    by_contra hge
    push Not at hge
    have hbad := h2 {a} (by simpa using hge)
    simp at hbad
    linarith
  have hAsum : ∑ j ∈ A, t j < σ := by
    by_contra hge
    push Not at hge
    by_cases heq : ∑ j ∈ A, t j = σ
    · have hbad := h2 A (by linarith)
      linarith
    · have hlt : σ < ∑ j ∈ A, t j := lt_of_le_of_ne hge (Ne.symm heq)
      obtain ⟨S, _, hS1, hS2⟩ := exists_greedy_subset A t σ hσ0 hAsmall hlt
      have hbad := h2 S (le_of_lt hS1)
      linarith
  have hMgt : ∀ j ∈ M, 1 / 3 - δ < t j := fun j hj => (Finset.mem_filter.1 hj).2
  have hMlt : ∀ j ∈ M, t j < 1 / 3 + lam := fun j _ => h1 j
  have hMcard_ge3 : 3 ≤ M.card := by
    by_contra hlt3
    have hle2 : M.card ≤ 2 := by omega
    have hMsum_le : ∑ j ∈ M, t j ≤ (M.card : ℝ) * (1 / 3 + lam) := by
      calc ∑ j ∈ M, t j ≤ ∑ _j ∈ M, (1 / 3 + lam) :=
            Finset.sum_le_sum (fun j hj => le_of_lt (hMlt j hj))
        _ = (M.card : ℝ) * (1 / 3 + lam) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (M.card : ℝ) ≤ 2 := by exact_mod_cast hle2
    have hpos : 0 ≤ 1 / 3 + lam := by
      by_cases hMempty : M.Nonempty
      · obtain ⟨j, hj⟩ := hMempty
        linarith [ht0 j, hMlt j hj]
      · rw [Finset.not_nonempty_iff_eq_empty] at hMempty
        rw [hMempty, Finset.sum_empty] at hsplit
        linarith
    have : (M.card : ℝ) * (1 / 3 + lam) ≤ 2 * (1 / 3 + lam) := by nlinarith
    linarith
  have hMcard_le3 : M.card ≤ 3 := by
    by_contra hgt3
    have hge4 : 4 ≤ M.card := by omega
    have hMsum_ge : (M.card : ℝ) * (1 / 3 - δ) ≤ ∑ j ∈ M, t j := by
      calc (M.card : ℝ) * (1 / 3 - δ) = ∑ _j ∈ M, (1 / 3 - δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ M, t j := Finset.sum_le_sum (fun j hj => le_of_lt (hMgt j hj))
    have hcard_r : (4 : ℝ) ≤ M.card := by exact_mod_cast hge4
    have hAsum_nn : 0 ≤ ∑ j ∈ A, t j := Finset.sum_nonneg (fun j _ => ht0 j)
    have : 4 * (1 / 3 - δ) ≤ (M.card : ℝ) * (1 / 3 - δ) := by nlinarith
    linarith
  refine ⟨by omega, hMlt, hAsum⟩

/-! ## Section 2: Exact Spectral Equivalence (Watt Theorem 10 ↔ DPR Proposition 3.1) -/

/-- For every positive `C, D, N, R, S` and spectral gap parameter `v ∈ ℝ`, Watt's
Theorem 10 regular and exceptional kernels over `Z[i]` (with `L = S*C/D`, `Q = R*S`,
`X^2 = C*D*R*S/N`) equal the Drappeau-Pratt-Radziwill Proposition 3.1 kernels identically. -/
theorem watt_dpr_spectral_equivalence (C D N R S v : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hN : 0 < N) (hR : 0 < R) (hS : 0 < S) :
    let L := S * C / D
    let Q := R * S
    let X2 := C * D * R * S / N
    let K_reg_watt := (1 / L) * C ^ 2 * S * (L + Q) * (N + Q)
    let K_reg_dpr := C * S * (R * S + N) * (C + R * D)
    let exc_base := X2 / (((N + Q) / N) * ((L + Q) ^ 2 / L))
    (K_reg_watt = K_reg_dpr) ∧
    (K_reg_watt * exc_base ^ v =
      C ^ (1 + 2 * v) * D * S * ((R * S + N) * R) ^ (1 - v) *
        ((C + R * D) / (R * D)) ^ (1 - 2 * v)) := by
  dsimp only
  have h1 : (1 / (S * C / D)) * C ^ 2 * S * (S * C / D + R * S) * (N + R * S) =
      C * S * (R * S + N) * (C + R * D) := by
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hbase :
      C * D * R * S / N / (((N + R * S) / N) * ((S * C / D + R * S) ^ 2 / (S * C / D))) =
      C ^ 2 * D ^ 2 * R / ((C + R * D) ^ 2 * (R * S + N)) := by
    have hNR : 0 < R * S + N := by positivity
    have hCD : 0 < C + R * D := by positivity
    field_simp
    ring
  rw [hbase]
  have hpos1 : 0 < C + R * D := by positivity
  have hpos2 : 0 < R * S + N := by positivity
  have hpos3 : 0 < R * D := by positivity
  have hpos4 : 0 < (R * S + N) * R := by positivity
  have hpos5 : 0 < (C + R * D) / (R * D) := by positivity
  have hpos6 : 0 < C ^ 2 * D ^ 2 * R := by positivity
  have hpos7 : 0 < (C + R * D) ^ 2 * (R * S + N) := by positivity
  -- Rewrite all real powers into products of base powers
  rw [Real.div_rpow (le_of_lt hpos6) (le_of_lt hpos7),
      Real.mul_rpow (by positivity) (le_of_lt hR),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (le_of_lt hpos2),
      ← Real.rpow_natCast C 2, ← Real.rpow_mul (le_of_lt hC),
      ← Real.rpow_natCast D 2, ← Real.rpow_mul (le_of_lt hD),
      ← Real.rpow_natCast (C + R * D) 2, ← Real.rpow_mul (le_of_lt hpos1)]
  rw [Real.rpow_add hC, Real.rpow_one,
      Real.mul_rpow (le_of_lt hpos2) (le_of_lt hR),
      Real.div_rpow (le_of_lt hpos1) (le_of_lt hpos3),
      Real.mul_rpow (le_of_lt hR) (le_of_lt hD),
      Real.rpow_sub hpos2, Real.rpow_one,
      Real.rpow_sub hR, Real.rpow_one,
      Real.rpow_sub hpos1, Real.rpow_one,
      Real.rpow_sub hR, Real.rpow_one,
      Real.rpow_sub hD, Real.rpow_one]
  push_cast
  have hC2 : C ^ (2 * v) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hC _)
  have hD2 : D ^ (2 * v) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hD _)
  have hR1 : R ^ v ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hR _)
  have hR2 : R ^ (2 * v) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hR _)
  have hCD2 : (C + R * D) ^ (2 * v) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos1 _)
  have hNR1 : (R * S + N) ^ v ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos2 _)
  have hR_split : R ^ (2 * v) = R ^ v * R ^ v := by
    rw [← Real.rpow_add hR]; ring_nf
  field_simp [hC2, hD2, hR1, hR2, hCD2, hNR1]
  rw [hR_split]
  ring

/-! ## Section 3: Complete Simultaneous Exponent & GRH Non-Vanishing Certificates -/

/-- Complete system of 16 simultaneous inequalities on `(λ, δ, σ, ρ)` required by
Proposition 3.5, Lemma 4.1 (combinatorial trichotomy), Type `d_1`, Type `d_2`,
Type `II` (`D_1`, `D_2`, `D_3`, `M_1 - M_3`), and the conductor window `R = X^ρ`. -/
def AdmissibleExponents (θ w lam del sig rho : ℝ) : Prop :=
  let B1 := 1 - 9 / 2 * w
  let B2 := 2 / 3 - 8 / 3 * w
  let B3 := (1 - 2 * θ - (4 - θ) * w) / (1 - 3 * θ)
  let B4 := 2 / 3 - (7 - 2 * θ) * w / (3 * (1 - 2 * θ))
  -- Positivity and combinatorial trichotomy (Lemma 4.1)
  0 < lam ∧ 0 < del ∧ 0 < sig ∧ 0 < rho ∧
  del < 1 / 12 ∧
  sig ≤ 1 / 6 - del / 2 ∧
  2 * lam + sig < 1 / 3 ∧
  -- Type d_1
  w / (3 * (2 + w)) < lam ∧
  rho < (4 + w) / (9 * (2 + w)) ∧
  -- Type d_2
  del < 1 / 12 - w / (2 * (2 + w)) ∧
  lam < 1 / 6 - w / (2 * (2 + w)) ∧
  rho < 1 / 6 ∧
  -- Type II: D_2, D_3, M_1 - M_3, and trivial-range cutoff
  rho < (4 - w) / (15 * (2 + w)) ∧
  rho < 2 / 3 * lam + 2 * (1 - w) / (9 * (2 + w)) ∧
  w / (2 + w) < sig ∧ sig < 1 / 3 - del ∧
  w / (2 * (2 + w)) < rho ∧
  -- Type II: all four D_1 dispersion bounds
  (1 / 3 - del) * (2 + w) < B1 ∧
  (1 / 3 - del) * (2 + w) < B2 ∧
  (1 / 3 - del) * (2 + w) < B3 ∧
  (1 / 3 - del) * (2 + w) < B4 ∧
  -- Conductor window of Proposition 3.5: X^{11/20} Q^{-1} < R < Q^{2/3} X^{-2/9}
  11 / 20 - 1 / (2 + w) < rho ∧
  rho < 2 / (3 * (2 + w)) - 2 / 9

/-- Master simultaneous-existence lemma: whenever `0 < w < 2/41` and all four Type II
dispersion exponents `B_k(θ, w)` strictly exceed `1/2 + 3*w/4`, there exist explicit
parameters `(lam, del, sig, rho)` simultaneously satisfying all 16 inequalities of
`AdmissibleExponents θ w lam del sig rho`. -/
lemma exists_admissible_exponents (θ w : ℝ) (hw0 : 0 < w) (hw : w < 2 / 41)
    (hB1 : 1 / 2 + 3 / 4 * w < 1 - 9 / 2 * w)
    (hB2 : 1 / 2 + 3 / 4 * w < 2 / 3 - 8 / 3 * w)
    (hB3 : 1 / 2 + 3 / 4 * w < (1 - 2 * θ - (4 - θ) * w) / (1 - 3 * θ))
    (hB4 : 1 / 2 + 3 / 4 * w < 2 / 3 - (7 - 2 * θ) * w / (3 * (1 - 2 * θ))) :
    ∃ lam del sig rho : ℝ, AdmissibleExponents θ w lam del sig rho := by
  have h2w : 0 < 2 + w := by linarith
  set B1 := 1 - 9 / 2 * w
  set B2 := 2 / 3 - 8 / 3 * w
  set B3 := (1 - 2 * θ - (4 - θ) * w) / (1 - 3 * θ)
  set B4 := 2 / 3 - (7 - 2 * θ) * w / (3 * (1 - 2 * θ))
  set lo := max (0 : ℝ)
    (max (1 / 3 - B1 / (2 + w))
      (max (1 / 3 - B2 / (2 + w))
        (max (1 / 3 - B3 / (2 + w)) (1 / 3 - B4 / (2 + w)))))
  set hi := 1 / 12 - w / (2 * (2 + w))
  have hhi_pos : 0 < hi := by
    have : hi = (2 - 5 * w) / (12 * (2 + w)) := by dsimp only [hi]; field_simp; ring
    rw [this]; exact div_pos (by linarith) (by positivity)
  have hlt_of_B : ∀ B : ℝ, 1 / 2 + 3 / 4 * w < B → 1 / 3 - B / (2 + w) < hi := by
    intro B hB
    have hdiff : hi - (1 / 3 - B / (2 + w)) = (B - (1 / 2 + 3 / 4 * w)) / (2 + w) := by
      dsimp only [hi]; field_simp; ring
    linarith [div_pos (by linarith : 0 < B - (1 / 2 + 3 / 4 * w)) h2w]
  have hlo_lt_hi : lo < hi := by
    simp only [lo, max_lt_iff]
    exact ⟨hhi_pos, hlt_of_B B1 hB1, hlt_of_B B2 hB2, hlt_of_B B3 hB3, hlt_of_B B4 hB4⟩
  refine ⟨1 / 10, (lo + hi) / 2, 1 / 30, 1 / 12, ?_⟩
  have hlo0 : 0 ≤ lo := le_max_left _ _
  have hdel_gt_lo : lo < (lo + hi) / 2 := by linarith
  have hdel_lt_hi : (lo + hi) / 2 < hi := by linarith
  have hhi_lt_12 : hi < 1 / 12 := by
    dsimp only [hi]
    have : 0 < w / (2 * (2 + w)) := div_pos hw0 (by positivity)
    linarith
  have hB_bound : ∀ B : ℝ, 1 / 3 - B / (2 + w) ≤ lo → (1 / 3 - (lo + hi) / 2) * (2 + w) < B := by
    intro B hle
    have h1 : 1 / 3 - (lo + hi) / 2 < B / (2 + w) := by linarith
    exact (lt_div_iff₀ h2w).1 h1
  unfold AdmissibleExponents
  dsimp only
  refine ⟨by norm_num, by linarith, by norm_num, by norm_num,
          by linarith, by linarith, by norm_num, ?_, ?_,
          hdel_lt_hi, ?_, by norm_num, ?_, ?_, ?_, by linarith, ?_,
          hB_bound B1 ((le_max_left _ _).trans (le_max_right _ _)),
          hB_bound B2 (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
          hB_bound B3 ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)),
          hB_bound B4 ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)),
          ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · have : (1 / 6 - w / (2 * (2 + w))) - 1 / 10 = (4 - 13 * w) / (30 * (2 + w)) := by field_simp; ring
    linarith [div_pos (by linarith : 0 < 4 - 13 * w) (by positivity : 0 < 30 * (2 + w))]
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · have : (2 / 3 * (1 / 10) + 2 * (1 - w) / (9 * (2 + w))) - 1 / 12 =
        (34 - 43 * w) / (180 * (2 + w)) := by field_simp; ring
    linarith [div_pos (by linarith : 0 < 34 - 43 * w) (by positivity : 0 < 180 * (2 + w))]
  · rw [div_lt_iff₀ h2w]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · have hnum : (1 / 12 : ℝ) - (11 / 20 - 1 / (2 + w)) = (1 - 7 * w) / (15 * (2 + w)) := by
      field_simp; ring
    linarith [div_pos (by linarith : 0 < 1 - 7 * w) (by positivity : 0 < 15 * (2 + w))]
  · have : (2 / (3 * (2 + w)) - 2 / 9) - 1 / 12 = (2 - 11 * w) / (36 * (2 + w)) := by
      field_simp; ring
    linarith [div_pos (by linarith : 0 < 2 - 11 * w) (by positivity : 0 < 36 * (2 + w))]

/-- Simultaneous exponent certification for Blomer-Brumley (`θ = 7/64`, `w < 50/1093`):
for every `0 < w < 50/1093`, there exist `(λ, δ, σ, ρ)` simultaneously satisfying all 16
inequalities of `AdmissibleExponents (7/64) w λ δ σ ρ`. -/
theorem exponents_blomer_brumley (w : ℝ) (hw0 : 0 < w) (hw : w < 50 / 1093) :
    ∃ lam del sig rho : ℝ, AdmissibleExponents (7 / 64) w lam del sig rho :=
  exists_admissible_exponents (7 / 64) w hw0 (by linarith)
    (by linarith) (by linarith) (by norm_num; linarith) (by norm_num; linarith)

/-- Simultaneous exponent certification for Kim-Shahidi (`θ = 1/9`, `w < 14/307`). -/
theorem exponents_kim_shahidi (w : ℝ) (hw0 : 0 < w) (hw : w < 14 / 307) :
    ∃ lam del sig rho : ℝ, AdmissibleExponents (1 / 9) w lam del sig rho :=
  exists_admissible_exponents (1 / 9) w hw0 (by linarith)
    (by linarith) (by linarith) (by norm_num; linarith) (by norm_num; linarith)

/-- Simultaneous exponent certification under Generalized Selberg (`θ = 0`, `w < 2/41`). -/
theorem exponents_selberg (w : ℝ) (hw0 : 0 < w) (hw : w < 2 / 41) :
    ∃ lam del sig rho : ℝ, AdmissibleExponents 0 w lam del sig rho :=
  exists_admissible_exponents 0 w hw0 hw
    (by linarith) (by linarith) (by norm_num; linarith) (by norm_num; linarith)

/-- Exact rational GRH non-vanishing certificates `1 - (2 + κ)⁻¹` for Blomer-Brumley
(`1143/2236 > 0.51118`), Kim-Shahidi (`321/628 > 0.51114`), and Selberg (`43/84 > 0.51190`). -/
theorem grh_nonvanishing_certificates :
    (1 - (1 : ℚ) / (2 + 50 / 1093) = 1143 / 2236) ∧
    ((51118 / 100000 : ℚ) < 1143 / 2236) ∧
    ((1 / 2 : ℚ) < 1143 / 2236) ∧
    (1 - (1 : ℚ) / (2 + 14 / 307) = 321 / 628) ∧
    ((51114 / 100000 : ℚ) < 321 / 628) ∧
    (1 - (1 : ℚ) / (2 + 2 / 41) = 43 / 84) ∧
    ((51190 / 100000 : ℚ) < 43 / 84) := by
  norm_num

#print axioms combinatorial_trichotomy
#print axioms watt_dpr_spectral_equivalence
#print axioms exponents_blomer_brumley
#print axioms exponents_kim_shahidi
#print axioms exponents_selberg
#print axioms grh_nonvanishing_certificates

end OneLevelDensityQi
