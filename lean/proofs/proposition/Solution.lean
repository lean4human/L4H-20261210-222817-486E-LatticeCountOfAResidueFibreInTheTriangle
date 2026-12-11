import Target

-- In each sum layer, place the two halves along the new row and column.
private def pack (parity u v : ℤ) : ℤ × ℤ :=
  let layer := (u + v) / 2
  if u ≤ layer then (layer, u) else (u - layer - 1, layer + parity)

private theorem pack_bounds {parity t u v : ℤ} (hp : 0 ≤ parity ∧ parity < 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : (u + v) % 2 = parity) (ht : u + v ≤ t) :
    0 ≤ (pack parity u v).1 ∧ (pack parity u v).1 < (t - parity) / 2 + 1 ∧
      0 ≤ (pack parity u v).2 ∧ (pack parity u v).2 < (t - parity) / 2 + 1 + parity := by
  unfold pack
  dsimp only
  split <;> dsimp only <;> omega

private theorem pack_injective {parity u v u' v' : ℤ} (_hp : 0 ≤ parity ∧ parity < 2)
    (hv : 0 ≤ v) (hv' : 0 ≤ v')
    (hs : (u + v) % 2 = parity) (hs' : (u' + v') % 2 = parity)
    (heq : pack parity u v = pack parity u' v') : u = u' ∧ v = v' := by
  unfold pack at heq
  dsimp only at heq
  split at heq <;> split at heq <;> simp only [Prod.mk.injEq] at heq <;> omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n M hn hM a b
  have hMpos : 0 < M := by omega
  have hMne : M ≠ 0 := ne_of_gt hMpos
  let S : Set (ℤ × ℤ) := {p | 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < n ∧ n ≤ p.1 + p.2 ∧
    p.1 ≡ a [ZMOD M] ∧ p.2 ≡ b [ZMOD M]}
  change (S.ncard : ℝ) ≤ _
  let c := (a % M + b % M - n) / M
  let d := (a % M - b % M - 1) / M
  let parity := (c + d) % 2
  let t := n / M
  let layerMax := (t - parity) / 2
  let width := layerMax + 1
  let height := width + parity
  have hparity : 0 ≤ parity ∧ parity < 2 := by dsimp [parity]; omega
  have ht : 0 ≤ t := Int.ediv_nonneg (by omega) (by omega)
  have hwidth : 0 ≤ width := by dsimp [width, layerMax]; omega
  have hheight : 0 ≤ height := by dsimp [height]; omega
  let u (p : ℤ × ℤ) := (p.1 + p.2 - n) / M
  let v (p : ℤ × ℤ) := (p.1 - p.2 - 1) / M
  have coordinates {p : ℤ × ℤ} (hp : p ∈ S) :
      u p = p.1 / M + p.2 / M + c ∧ v p = p.1 / M - p.2 / M + d := by
    obtain ⟨_, _, _, _, ha, hb⟩ := hp
    change p.1 % M = a % M at ha
    change p.2 % M = b % M at hb
    have hm := Int.emod_add_mul_ediv p.1 M
    have hk := Int.emod_add_mul_ediv p.2 M
    rw [ha] at hm
    rw [hb] at hk
    constructor
    · dsimp [u, c]
      rw [show p.1 + p.2 - n =
          (a % M + b % M - n) + M * (p.1 / M + p.2 / M) by linarith [mul_add M (p.1 / M) (p.2 / M)],
        Int.add_mul_ediv_left _ _ hMne]
      ring
    · dsimp [v, d]
      rw [show p.1 - p.2 - 1 =
          (a % M - b % M - 1) + M * (p.1 / M - p.2 / M) by linarith [mul_sub M (p.1 / M) (p.2 / M)],
        Int.add_mul_ediv_left _ _ hMne]
      ring
  have sumParity {p : ℤ × ℤ} (hp : p ∈ S) : (u p + v p) % 2 = parity := by
    rw [(coordinates hp).1, (coordinates hp).2]
    dsimp [parity]
    omega
  have vNonneg {p : ℤ × ℤ} (hp : p ∈ S) : 0 ≤ v p :=
    Int.ediv_nonneg (by have := hp.2.1; omega) (by omega)
  have fits {p : ℤ × ℤ} (hp : p ∈ S) :
      0 ≤ (pack parity (u p) (v p)).1 ∧ (pack parity (u p) (v p)).1 < width ∧
      0 ≤ (pack parity (u p) (v p)).2 ∧ (pack parity (u p) (v p)).2 < height := by
    have hmn := hp.2.2.1
    have hsum := hp.2.2.2.1
    have hu : 0 ≤ u p := Int.ediv_nonneg (by omega) (by omega)
    have hsumBound : u p + v p ≤ t := by
      apply (Int.le_ediv_iff_mul_le hMpos).2
      have huM := Int.ediv_mul_le (p.1 + p.2 - n) hMne
      have hvM := Int.ediv_mul_le (p.1 - p.2 - 1) hMne
      rw [add_mul]
      dsimp [u, v]
      linarith
    exact pack_bounds hparity hu (vNonneg hp) (sumParity hp) hsumBound
  let rectangle := Finset.Ico (0 : ℤ) width ×ˢ Finset.Ico (0 : ℤ) height
  let embed (p : ℤ × ℤ) := pack parity (u p) (v p)
  have hmaps : Set.MapsTo embed S (rectangle : Set (ℤ × ℤ)) := by
    intro p hp
    obtain ⟨hx0, hx1, hy0, hy1⟩ := fits hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hx0, hx1⟩,
      Finset.mem_Ico.mpr ⟨hy0, hy1⟩⟩
  have hinj : Set.InjOn embed S := by
    intro p hp q hq heq
    obtain ⟨huv, hvv⟩ := pack_injective hparity (vNonneg hp) (vNonneg hq)
      (sumParity hp) (sumParity hq) heq
    obtain ⟨hup, hvp⟩ := coordinates hp
    obtain ⟨huq, hvq⟩ := coordinates hq
    obtain ⟨_, _, _, _, hap, hbp⟩ := hp
    obtain ⟨_, _, _, _, haq, hbq⟩ := hq
    exact Prod.ext (Int.ext_ediv_emod (by omega) (hap.trans haq.symm))
      (Int.ext_ediv_emod (by omega) (hbp.trans hbq.symm))
  have hcard := Set.ncard_le_ncard_of_injOn embed hmaps hinj rectangle.finite_toSet
  dsimp [rectangle] at hcard
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Ico, Int.card_Ico,
    sub_zero, sub_zero] at hcard
  have hcardR : (S.ncard : ℝ) ≤ (width : ℝ) * (height : ℝ) := by
    have hc : (S.ncard : ℝ) ≤ ((width.toNat * height.toNat : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_mul] at hc
    have hwCast : (width.toNat : ℝ) = (width : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hwidth
    have hhCast : (height.toNat : ℝ) = (height : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hheight
    rwa [hwCast, hhCast] at hc
  have htotal : width + height ≤ t + 2 := by dsimp [width, height, layerMax]; omega
  have htotalR : (width : ℝ) + (height : ℝ) ≤ (n : ℝ) / (M : ℝ) + 2 := by
    have hmR : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hdiv : (t : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
      apply (le_div_iff₀ hmR).2
      exact_mod_cast Int.ediv_mul_le n hMne
    have hh : (width : ℝ) + (height : ℝ) ≤ (t : ℝ) + 2 := by exact_mod_cast htotal
    linarith
  have hwR : (0 : ℝ) ≤ width := by exact_mod_cast hwidth
  have hhR : (0 : ℝ) ≤ height := by exact_mod_cast hheight
  have hmR : (0 : ℝ) < M := by exact_mod_cast hMpos
  calc
    (S.ncard : ℝ) ≤ (width : ℝ) * (height : ℝ) := hcardR
    _ ≤ ((width : ℝ) + (height : ℝ)) ^ 2 / 4 := by nlinarith [sq_nonneg ((width : ℝ) - (height : ℝ))]
    _ ≤ ((n : ℝ) / (M : ℝ) + 2) ^ 2 / 4 := by gcongr
    _ = ((n : ℝ) + 2 * (M : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by field_simp
