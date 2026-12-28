import AdS5CFT4.Localization.CanonicalD5Bridge

/-! # SU(N), dimension-normalized, macroscopic antisymmetric Wilson loop
The exact center removal is order one in log W at fixed coupling and
therefore disappears from free energy per N. Dividing by the actual
representation dimension costs the zero-source canonical entropy, which
still vanishes after dividing by √λ at strong coupling. -/
open Real Set Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CanonicalObservable
open ExteriorWilson D5Flux D5Occupation D5Dictionary

theorem zero_exterior (N k : ℕ) : extU N k 0=(N.choose k:ℝ) := by
  have Z (s : Finset (Fin N)) : charges s 0=0 := by ext i;simp [charges]
  rw [extU]
  simp only [Z,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [(partition_pos N).ne'];rfl

def suRate (N k : ℕ) (u : ℝ) :=
  log (extSU N k (orbit N u)/(N.choose k:ℝ))/N

theorem exact_su_rate {N k : ℕ} (hN : 0<N) (hk : k≤N) {u : ℝ} (hu : 0≤u) :
    suRate N k u=rate N k u-rate N k 0-filling N k^2*u/(2*N) := by
  have n : 0<(N:ℝ) := by exact_mod_cast hN
  have d : (0:ℝ)<N.choose k := by exact_mod_cast Nat.choose_pos hk
  have s : orbit N u^2=u/N := Real.sq_sqrt (div_nonneg hu n.le)
  unfold suRate rate
  rw [exterior_SU_factor hN,log_div (mul_pos (exp_pos _) (ext_pos hk _)).ne' d.ne',
    log_mul (exp_pos _).ne' (ext_pos hk _).ne',log_exp,show orbit N 0=0 by simp [orbit],zero_exterior]
  unfold filling
  rw [mul_pow,s];field_simp;ring

theorem su_fixed_filling {u ν : ℝ} (hu : 0≤u) (lo : 0<ν) (hi : ν<1)
    (k : ℕ → ℕ) (hk : ∀ N,k N≤N) (frac : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 ν)) :
    Tendsto (fun N ↦ suRate N (k N) u) atTop (𝓝 (level u ν-level 0 ν)) := by
  have c := ((frac.pow 2).mul_const (u/2)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  simp only [mul_zero] at c
  have H := ((fixed_filling_limit hu lo hi k hk frac).sub
    (fixed_filling_limit (u:=0) (by norm_num) lo hi k hk frac)).sub c
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [exact_su_rate hn (hk N) hu];ring

def suPlanar (b ν : ℝ) := free b ν-level 0 ν/b

theorem tracefree_to_probe {θ : ℝ} (hθ : θ∈Set.Icc 0 π) (lo : 0<fraction θ) (hi : fraction θ<1)
    (k : ℕ → ℕ) (hk : ∀ N,k N≤N) (frac : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 (fraction θ))) :
    (∀ b : ℝ,0<b → Tendsto (fun N ↦ suRate N (k N) (b^2/4)/b) atTop (𝓝 (suPlanar b (fraction θ)))) ∧
      Tendsto (fun b ↦ suPlanar b (fraction θ)) atTop (𝓝 (2/(3*π)*sin θ^3)) := by
  constructor
  · intro b hb
    have h := (su_fixed_filling (u:=b^2/4) (by positivity) lo hi k hk frac).div_const b
    rw [equal_levels hb hθ,sub_div,mul_comm b,mul_div_cancel_right₀ _ hb.ne'] at h
    exact h
  ·
    have e := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (level 0 (fraction θ))
    simp only [mul_zero] at e
    simpa only [suPlanar,div_eq_mul_inv,sub_zero] using (canonical_strong hθ).sub e
#print axioms tracefree_to_probe
end AdS5CFT4.Localization.CanonicalObservable
