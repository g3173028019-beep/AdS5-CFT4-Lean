import AdS5CFT4.Localization.ExteriorDiluteLimit
/-! Exact center factor for the dilute antisymmetric Wilson
and the actual simultaneous rank/charge limit at fixed coupling. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.ExteriorDilute
open ExteriorWilson

def ratioSU(N k:ℕ)(u:ℝ):ℝ:=(extSU N k (source N u)/(N.choose k:ℝ))/(wilsonSU N (source N u))^k

def centerExponent(N k:ℕ)(u:ℝ):ℝ:=-((k:ℝ)^2-k)*u/(2*(N:ℝ)^2)

theorem exact_ratioSU{N k:ℕ}(N0:0<N)(K:k≤N){u:ℝ}(U:0≤u):
    ratioSU N k u=exp (centerExponent N k u)*ratioU N k u:=by
  rw [ratioSU,exterior_SU_factor N0,wilsonSU_factor N N0]
  simp only [mul_pow,←exp_natCast_mul]
  have A:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have E:exp (-((k:ℝ)^2*(source N u)^2)/(2*(N:ℝ)))=
      exp (centerExponent N k u)*exp ((k:ℝ)*(-(source N u)^2/(2*(N:ℝ)))):=by
    rw [←exp_add]
    congr 1
    unfold centerExponent source
    rw [sq_sqrt (by positivity)]
    field_simp [A] <;> ring
  rw [E]
  unfold ratioU
  have B:wilson N (source N u)≠0:=(wilson_positive N0 _).ne'
  have C:(N.choose k:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos K).ne'
  field_simp [exp_ne_zero _,B,C] <;> ring

theorem centerExponent_limit(u:ℝ)(U:0≤u)(k:ℕ → ℕ)
    (K:Tendsto (fun N:ℕ=>(k N:ℝ)^2/(N:ℝ)) atTop (𝓝 0)):
    Tendsto (fun N:ℕ=>centerExponent N (k N) u) atTop (𝓝 0):=by
  have A:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H:=(K.mul A).const_mul (u/2)
  simp only [mul_zero,zero_mul] at H
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  have N1:0<(N:ℝ):=by exact_mod_cast N0
  have K1:(k N:ℝ)≤(k N:ℝ)^2:=by
    rcases Nat.eq_zero_or_pos (k N) with H|H
    · simp [H]
    · have Q:(1:ℝ)≤k N:=by exact_mod_cast H
      nlinarith [mul_nonneg (sub_nonneg.mpr Q) (show (0:ℝ)≤k N by positivity)]
  have Q:centerExponent N (k N) u ≤ 0:=by
    unfold centerExponent
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr K1)) U) (by positivity)
  rw [Real.norm_of_nonpos Q]
  unfold centerExponent
  rw [show -(-(↑(k N)^2 - ↑(k N)) * u / (2 * (N:ℝ)^2)) = (((k N:ℝ)^2-k N)*u)/(2*(N:ℝ)^2) by ring]

  calc
    _≤((k N:ℝ)^2*u)/(2*(N:ℝ)^2):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) U
    _=_:=by ring

theorem dilute_SU_limit(u:ℝ)(U:0≤u)(k:ℕ → ℕ)
    (K:Tendsto (fun N:ℕ=>(k N:ℝ)^2/(N:ℝ)) atTop (𝓝 0))
    (KN:∀ᶠ N in atTop,k N≤N):
    Tendsto (fun N:ℕ=>ratioSU N (k N) u) atTop (𝓝 1):=by
  have H:=((centerExponent_limit u U k K).rexp).mul (dilute_U_limit u U k K KN)
  simp only [exp_zero,one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),KN] with N N0 K0
  exact (exact_ratioSU N0 K0 U).symm

#print axioms dilute_SU_limit
end AdS5CFT4.Localization.ExteriorDilute
