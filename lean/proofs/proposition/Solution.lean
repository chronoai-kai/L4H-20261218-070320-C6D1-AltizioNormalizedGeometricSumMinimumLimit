-- trureturing-ref: 6f15197a76bdfa4c5c7527834a3473a82aabbc8c
import Mathlib
import Target
import D5.S3.Zeros.AltizioStrongDiskBound

open Filter Topology

noncomputable def Altizio.values (n : ℕ) : Set ℝ :=
  {x | ∃ z : ℂ, ‖z - 2‖ ≤ 1 ∧ x = ‖(∑ k ∈ Finset.range n, z ^ k) / z‖}

theorem Altizio.norm_ge_one {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : 1 ≤ ‖z‖ := by
  have h := norm_sub_norm_le (2 : ℂ) z
  rw [norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  linarith

theorem Altizio.values_nonempty (n : ℕ) : (Altizio.values n).Nonempty :=
  ⟨_, 2, by simp, rfl⟩

theorem Altizio.values_bddBelow (n : ℕ) : BddBelow (Altizio.values n) :=
  ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩

theorem Altizio.boundary_geometry {w : ℂ} (hw : ‖w‖ = 1) :
    let z : ℂ := 2 - starRingEnd ℂ w
    ‖z - 2‖ = 1 ∧ ‖z - 1‖ = ‖w - 1‖ ∧ ‖z - w‖ = ‖w - 1‖ ^ 2 := by
  dsimp only
  have first : (2 - starRingEnd ℂ w) - 2 = -(starRingEnd ℂ w) := by ring
  have second : (2 - starRingEnd ℂ w) - 1 = -(starRingEnd ℂ (w - 1)) := by
    rw [map_sub, map_one]
    ring
  rw [first, second, norm_neg, norm_neg, Complex.norm_conj, Complex.norm_conj, hw]
  have unit_sq : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have chord : ‖w - 1‖ ^ 2 = 2 - 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    linarith
  have difference : (2 - starRingEnd ℂ w) - w = ((‖w - 1‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [chord]
      ring
    · calc
        ((2 : ℂ) - starRingEnd ℂ w - w).im = 0 := by simp
        _ = ((↑(‖w - 1‖ ^ 2 : ℝ)) : ℂ).im := (Complex.ofReal_im _).symm
  rw [difference, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact ⟨rfl, rfl, rfl⟩

theorem Altizio.upper_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ z : ℂ, ‖z - 2‖ ≤ 1 ∧
      ‖(∑ k ∈ Finset.range n, z ^ k) / z‖ ≤
        (2 * Real.pi) * Real.exp ((2 * Real.pi)^2 / (n : ℝ)) := by
  have n_real : 0 < (n : ℝ) := by positivity
  have n_complex : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let t : ℝ := 2 * Real.pi / n
  let w : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  let z : ℂ := 2 - starRingEnd ℂ w
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have root : w ^ n = 1 := by
    rw [show w = Complex.exp ((t : ℂ) * Complex.I) from rfl, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    simp only [t, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    field_simp
  have w_ne : w ≠ 1 := by
    have theta : (t : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) / (n : ℂ) := by
      simp only [t, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast, Nat.cast_one, mul_one]
      ring
    intro eq_one
    have power_one : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) / (n : ℂ)) = 1 := by
      rwa [← theta]
    have eq_n := Nat.dvd_one.mp ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff
      (k := 1) (N := n) (by omega)).mp power_one)
    omega
  obtain ⟨hz, chord, displacement⟩ := Altizio.boundary_geometry hw
  change ‖z - 2‖ = 1 at hz
  change ‖z - 1‖ = ‖w - 1‖ at chord
  change ‖z - w‖ = ‖w - 1‖ ^ 2 at displacement
  have chord_pos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr w_ne)
  have z_ge := Altizio.norm_ge_one hz.le
  have bound_chord : ‖w - 1‖ ≤ t := by
    have ht : 0 ≤ t := by positivity
    simpa [w, mul_comm (t : ℂ), Real.norm_eq_abs, abs_of_nonneg ht] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t))
  let r : ℝ := 1 + t ^ 2
  have r_ge : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg t)
  have z_le : ‖z‖ ≤ r := calc
    ‖z‖ = ‖(z - w) + w‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ r := by
      rw [displacement, hw]
      have hh := pow_le_pow_left₀ (norm_nonneg (w - 1)) bound_chord 2
      dsimp [r]
      linarith
  let g : ℂ := ∑ k ∈ Finset.range n, z ^ k
  let b : ℂ := ∑ k ∈ Finset.range n, z ^ k * w ^ (n - 1 - k)
  have b_bound : ‖b‖ ≤ (n : ℝ) * r ^ n := calc
    ‖b‖ ≤ ∑ k ∈ Finset.range n, ‖z ^ k * w ^ (n - 1 - k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, r ^ n := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, norm_pow, norm_pow, hw, one_pow, mul_one]
      exact (pow_le_pow_left₀ (norm_nonneg _) z_le k).trans
        (pow_le_pow_right₀ r_ge (Finset.mem_range.mp hk).le)
    _ = _ := by simp
  have b_eq : b * (z - w) = g * (z - 1) := by
    rw [show b * (z - w) = z ^ n - w ^ n from geom_sum₂_mul z w n, root]
    exact (geom_sum_mul z n).symm
  have norms := congrArg (fun u : ℂ => ‖u‖) b_eq
  simp only [norm_mul, chord, displacement] at norms
  have norm_g : ‖g‖ = ‖b‖ * ‖w - 1‖ := by
    apply (mul_right_cancel₀ (ne_of_gt chord_pos))
    rw [← norms]
    ring
  have exp_bound : r ^ n ≤ Real.exp ((2 * Real.pi)^2 / (n : ℝ)) := calc
    r ^ n ≤ (Real.exp (t^2)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by simpa [r, add_comm] using Real.add_one_le_exp (t^2)) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [t]
      field_simp
  have nt : (n : ℝ) * t = 2 * Real.pi := by
    dsimp [t]
    field_simp
  refine ⟨z, hz.le, ?_⟩
  change ‖g / z‖ ≤ _
  calc
    ‖g / z‖ = ‖g‖ / ‖z‖ := norm_div _ _
    _ ≤ ‖g‖ := (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr
      (by nlinarith [norm_nonneg g])
    _ = ‖b‖ * ‖w - 1‖ := norm_g
    _ ≤ ((n : ℝ) * r ^ n) * t :=
      mul_le_mul b_bound bound_chord (norm_nonneg _) (by positivity)
    _ = (2 * Real.pi) * r ^ n := by rw [← nt]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left exp_bound (by positivity)

theorem Altizio.eventual_upper {a : ℝ} (ha : 2 * Real.pi < a) :
    ∀ᶠ n in atTop, sInf (Altizio.values n) < a := by
  have divide : Tendsto (fun n : ℕ => (2 * Real.pi)^2 / (n : ℝ)) atTop (nhds 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  have bound_limit : Tendsto (fun n : ℕ => (2 * Real.pi) *
      Real.exp ((2 * Real.pi)^2 / (n : ℝ))) atTop (nhds (2 * Real.pi)) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp divide).const_mul (2 * Real.pi)
  filter_upwards [eventually_ge_atTop (2 : ℕ), bound_limit.eventually_lt tendsto_const_nhds ha]
    with n hn hbound
  obtain ⟨z, hz, hb⟩ := Altizio.upper_witness n hn
  exact ((csInf_le (Altizio.values_bddBelow n) ⟨z, hz, rfl⟩).trans hb).trans_lt hbound

theorem Altizio.eventual_lower {a : ℝ} (ha : a < 2 * Real.pi) :
    ∀ᶠ n in atTop, a < sInf (Altizio.values n) := by
  have pi_pos := Real.pi_pos
  let b : ℝ := (max a 0 + 2 * Real.pi) / 2
  have hb_pos : 0 < b := by dsimp [b]; linarith [le_max_right a 0]
  have ha_b : a < b := by
    dsimp [b]
    linarith [le_max_left a 0]
  have hb_pi : b < 2 * Real.pi := by
    have hmax : max a 0 < 2 * Real.pi := max_lt ha (by positivity)
    dsimp [b]
    linarith
  let r : ℝ := 2 * Real.pi / b
  have r_gt : 1 < r := (lt_div_iff₀ hb_pos).mpr (by simpa using hb_pi)
  have br : b * r = 2 * Real.pi := by
    dsimp [r]
    field_simp
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 + 6 * b ≤ r ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt r_gt).eventually (eventually_ge_atTop _)
  have hn_pi : ∀ᶠ n : ℕ in atTop, 2 * Real.pi ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hn_pi, hlarge] with n hn hn_pi hlarge
  apply ha_b.trans_le
  apply le_csInf (Altizio.values_nonempty n)
  rintro x ⟨z, hz, rfl⟩
  have hz_ge := Altizio.norm_ge_one hz
  have hz_pos : 0 < ‖z‖ := by linarith
  let g : ℂ := ∑ k ∈ Finset.range n, z ^ k
  change b ≤ ‖g / z‖
  rw [norm_div]
  apply (le_div_iff₀ hz_pos).mpr
  by_cases hz_near : ‖z‖ ≤ r
  · have lower := D5.S3.Zeros.AltizioStrongDiskBound.result n hn z hz
    rw [min_eq_right hn_pi] at lower
    exact ((mul_le_mul_of_nonneg_left hz_near hb_pos.le).trans_eq br).trans lower
  · have norm_z_upper : ‖z‖ ≤ 3 := calc
      ‖z‖ = ‖(z - 2) + 2‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 := by
        have two_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [two_norm]
        linarith
    have norm_chord : ‖z - 1‖ ≤ 2 := calc
      ‖z - 1‖ = ‖(z - 2) + 1‖ := by congr 1; ring
      _ ≤ ‖z - 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
    have power_bound : 1 + 6 * b ≤ ‖z‖ ^ n :=
      hlarge.trans (pow_le_pow_left₀ (by linarith) (le_of_not_ge hz_near) n)
    have geom_balance : ‖z ^ n - 1‖ = ‖g‖ * ‖z - 1‖ := by
      rw [← geom_sum_mul z n, norm_mul]
    have reverse := norm_sub_norm_le (z ^ n) (1 : ℂ)
    rw [norm_pow, norm_one, geom_balance] at reverse
    have norm_g_lower : 3 * b ≤ ‖g‖ := by
      have product_bound := mul_le_mul_of_nonneg_left norm_chord (norm_nonneg g)
      linarith
    calc
      b * ‖z‖ ≤ b * 3 := mul_le_mul_of_nonneg_left norm_z_upper hb_pos.le
      _ ≤ ‖g‖ := by linarith

theorem wishpool_solution : wishpool_target_prop := by
  change Tendsto (fun n : ℕ => sInf (Altizio.values n)) atTop (nhds (2 * Real.pi))
  exact tendsto_order.mpr
    ⟨fun a ha => Altizio.eventual_lower ha, fun a ha => Altizio.eventual_upper ha⟩
