import Target

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

private def signedMoebius : ArithmeticFunction ℤ :=
  ⟨fun n => (-1 : ℤ) ^ (n + 1) * moebius n, by simp⟩

private theorem sign_eq (n : ℕ) :
    (-1 : ℤ) ^ (n + 1) = if 2 ∣ n then -1 else 1 := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [Nat.add_mod, h, Nat.dvd_iff_mod_eq_zero]
  · simp [Nat.add_mod, h, Nat.dvd_iff_mod_eq_zero]

private theorem signedMoebius_multiplicative : signedMoebius.IsMultiplicative := by
  refine ⟨by norm_num [signedMoebius], ?_⟩
  intro a b hab
  change (-1 : ℤ) ^ (a * b + 1) * moebius (a * b) =
    ((-1 : ℤ) ^ (a + 1) * moebius a) * ((-1 : ℤ) ^ (b + 1) * moebius b)
  rw [isMultiplicative_moebius.map_mul_of_coprime hab]
  simp only [sign_eq, Nat.prime_two.dvd_mul]
  by_cases ha : 2 ∣ a
  · have hb : ¬ 2 ∣ b := fun hb => by
      have h := Nat.dvd_gcd ha hb
      rw [hab.gcd_eq_one] at h
      norm_num at h
    simp [ha, hb]
  · by_cases hb : 2 ∣ b <;> simp [ha, hb]

private theorem mFun_eq (n : ℕ) : mFun n = ((ζ : ArithmeticFunction ℤ) * signedMoebius) n := by
  rw [coe_zeta_mul_apply]
  rfl

private theorem mFun_mul {a b : ℕ} (h : a.Coprime b) : mFun (a * b) = mFun a * mFun b := by
  simp only [mFun_eq]
  exact (isMultiplicative_zeta.natCast.mul signedMoebius_multiplicative).map_mul_of_coprime h

private theorem mFun_odd {q : ℕ} (hq : ¬ 2 ∣ q) : mFun q = if q = 1 then 1 else 0 := by
  calc
    mFun q = ∑ e ∈ q.divisors, moebius e := by
      unfold mFun
      apply Finset.sum_congr rfl
      intro e he
      have hne : ¬ 2 ∣ e := fun hd => hq (hd.trans (Nat.dvd_of_mem_divisors he))
      simp [sign_eq, hne]
    _ = ((ζ : ArithmeticFunction ℤ) * moebius) q := coe_zeta_mul_apply.symm
    _ = _ := by rw [coe_zeta_mul_moebius]; simp [one_apply]

private theorem mFun_two_pow (k : ℕ) (hk : 0 < k) : mFun (2 ^ k) = 2 := by
  rw [mFun_eq, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow Nat.prime_two]
  rw [Finset.sum_range_succ']
  have hterm (j : ℕ) : signedMoebius (2 ^ (j + 1)) = if j = 0 then 1 else 0 := by
    cases j with
    | zero => norm_num [signedMoebius, moebius_apply_prime Nat.prime_two]
    | succ j => simp [signedMoebius, moebius_apply_prime_pow Nat.prime_two]
  simp_rw [hterm]
  norm_num [Finset.sum_ite_eq', signedMoebius, hk]

private theorem mFun_off_powers {d : ℕ} (hd : d ≠ 0) (hpow : ¬ ∃ j : ℕ, d = 2 ^ j) :
    mFun d = 0 := by
  have hq : ¬ 2 ∣ ordCompl[2] d := Nat.not_dvd_ordCompl Nat.prime_two hd
  have hcop := (Nat.coprime_ordCompl Nat.prime_two hd).pow_left (d.factorization 2)
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self d 2
  have hq1 : ordCompl[2] d ≠ 1 := by
    intro h
    exact hpow ⟨d.factorization 2, by simpa [h] using hsplit.symm⟩
  conv_lhs => rw [← hsplit]
  rw [mFun_mul hcop, mFun_odd hq, ite_eq_right hq1, mul_zero]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn r hr w
  classical
  have hn0 : n ≠ 0 := by omega
  let s := (Finset.Icc 1 (padicValNat 2 n)).image fun j => 2 ^ j
  have hdiv (j : ℕ) : 2 ^ j ∣ n ↔ j ≤ padicValNat 2 n :=
    padicValNat_dvd_iff_le_of_ne_one (by decide) hn0
  have hs : insert 1 s ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨(hdiv j).mpr (Finset.mem_Icc.mp hj).2, hn0⟩
  have h1s : 1 ∉ s := by
    intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    exact (Nat.one_lt_pow (by have := (Finset.mem_Icc.mp hj).1; omega)
      (by decide : 1 < 2)).ne' he
  have hz (d : ℕ) (hd : d ∈ n.divisors) (hout : d ∉ insert 1 s) :
      (mFun d : ℂ) ^ r * w d = 0 := by
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 (Nat.dvd_of_mem_divisors hd)
    have hpow : ¬ ∃ j : ℕ, d = 2 ^ j := by
      rintro ⟨j, rfl⟩
      cases j with
      | zero => exact hout (by simp)
      | succ j =>
        apply hout
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨j + 1,
          Finset.mem_Icc.mpr ⟨by omega, (hdiv _).mp (Nat.dvd_of_mem_divisors hd)⟩, rfl⟩
    rw [mFun_off_powers hd0 hpow, Int.cast_zero, zero_pow (by omega : r ≠ 0), zero_mul]
  rw [← Finset.sum_subset hs hz, Finset.sum_insert h1s]
  have h_one : mFun 1 = 1 := by norm_num [mFun]
  rw [h_one, Int.cast_one, one_pow, one_mul]
  congr 1
  unfold s
  rw [Finset.sum_image (fun j _ k _ h => (Nat.pow_right_injective (by decide : 1 < 2)) h),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mFun_two_pow j (by have := (Finset.mem_Icc.mp hj).1; omega)]
  norm_num
