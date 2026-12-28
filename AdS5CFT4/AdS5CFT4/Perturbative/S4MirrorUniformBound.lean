import AdS5CFT4.Perturbative.S4MirrorRealIntegral
/-! # Uniform bound on real mirror momentum and the entire bound-state tower
The shifted Baxter factors stay a definite fraction of the joint radius
sqrt(q²+Q²) from every real root when Q≥8. This yields one bound in both
parameters, unlike the fixed-Q arc estimate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Real

def rho(Q q:ℝ):ℝ:=Real.sqrt (q^2+Q^2)

theorem rho_sq(Q q:ℝ):rho Q q^2=q^2+Q^2:=Real.sq_sqrt (by positivity)
theorem rho_nonneg(Q q:ℝ):0≤rho Q q:=Real.sqrt_nonneg _
theorem Q_le_rho(Q q:ℝ):Q≤rho Q q:=by
  apply le_of_sq_le_sq _ (rho_nonneg _ _)
  rw [rho_sq];nlinarith [sq_nonneg q]
theorem rho_pos {Q:ℝ}(H:0<Q)(q:ℝ):0<rho Q q:=H.trans_le (Q_le_rho Q q)

theorem shifted_real_P_lower {Q q s:ℝ}(H:8≤Q)(L:Q/2≤|s|):
    (rho Q q/8)^4≤‖P (((q:ℂ)+I*(s:ℂ))/2)‖:=by
  have S:Q^2/4≤s^2:=by
    have E:=pow_le_pow_left₀ (by linarith : 0≤Q/2) L 2
    rw [sq_abs] at E
    nlinarith
  have zsq:‖((q:ℂ)+I*(s:ℂ))/2‖^2=(q^2+s^2)/4:=by
    rw [norm_div,div_pow,Complex.sq_norm,normSq_apply]
    norm_num [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    <;>ring
  have B:rho Q q/4≤‖((q:ℂ)+I*(s:ℂ))/2‖:=by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [zsq,div_pow,rho_sq]
    nlinarith [sq_nonneg q]
  apply P_lower (by have:=rho_nonneg Q q;linarith)
  linarith [Q_le_rho Q q]

theorem R_real_lower {Q q:ℝ}(H:8≤Q):(rho Q q/8)^16≤‖R Q q‖:=by
  have M:Q/2≤|Q-1|:=by rw [abs_of_nonneg (by linarith)];linarith
  have U:Q/2≤|Q+1|:=by rw [abs_of_nonneg (by linarith)];linarith
  have a:=shifted_real_P_lower (q:=q) H (s:= -(Q-1)) (by rwa [abs_neg])
  have b:=shifted_real_P_lower (q:=q) H M
  have c:=shifted_real_P_lower (q:=q) H U
  have d:=shifted_real_P_lower (q:=q) H (s:= -(Q+1)) (by rwa [abs_neg])
  push_cast at a b c d
  unfold R
  simp only [norm_mul, mul_neg,←sub_eq_add_neg] at a b c d ⊢
  have E:=mul_le_mul (mul_le_mul (mul_le_mul a b (by positivity) (norm_nonneg _)) c
    (by positivity) (by positivity)) d (by positivity) (by positivity)
  convert E using 1 <;>ring

theorem D_real_norm(Q q:ℝ):‖D Q q‖=rho Q q^2:=by
  rw [rho_sq,show D Q q=((q^2+Q^2:ℝ):ℂ) by unfold D;push_cast;ring,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem A_real_upper {Q q:ℝ}(H:8≤Q):‖A Q q‖≤3*rho Q q^2:=by
  rw [rho_sq,show A Q q=(((460+35*Q^2-105*q^2)/288:ℝ):ℂ) by unfold A;push_cast;ring,
    Complex.norm_real,Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;>nlinarith [sq_nonneg q,sq_nonneg (Q-8)]

theorem C_real_upper {Q q:ℝ}(H:8≤Q):‖numFactor Q q‖≤8*rho Q q^4:=by
  let r:=rho Q q
  have r1:1≤r:=by dsimp [r];linarith [Q_le_rho Q q]
  have R4:1≤r^4:=by simpa using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) r1 4
  have E:=norm_sub_le (A Q q*D Q q) (2:ℂ)
  simp only [norm_mul,D_real_norm] at E
  norm_num at E
  have F:=mul_le_mul_of_nonneg_right (A_real_upper (q:=q) H) (by positivity:0≤r^2)
  unfold numFactor
  change ‖A Q q * D Q q - 2‖≤8*r^4
  change ‖A Q q * D Q q - 2‖≤‖A Q q‖*r^2+2 at E
  change ‖A Q q‖*r^2≤3*r^2*r^2 at F
  nlinarith

theorem rational_real_bound {Q q:ℝ}(H:8≤Q):
    ‖rationalKernel Q q‖≤(2:ℝ)^58*Q^2/(q^2+Q^2)^8:=by
  let r:=rho Q q
  have r0:0<r:=rho_pos (by linarith) q
  have Q0:0≤Q:=by linarith
  have RR:(r/8)^16≤‖R Q q‖:=R_real_lower H
  have NN:‖numFactor Q q‖^2≤(8*r^4)^2:=pow_le_pow_left₀ (norm_nonneg _) (C_real_upper H) 2
  have DenPos:0<(r^2)^4*(r/8)^16:=by positivity
  have Den:(r^2)^4*(r/8)^16≤(r^2)^4*‖R Q q‖:=mul_le_mul_of_nonneg_left RR (by positivity)
  unfold rationalKernel
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Q0,D_real_norm]
  norm_num
  change 16*Q^2*‖numFactor Q q‖^2/((r^2)^4*‖R Q q‖)≤_
  calc
    _≤16*Q^2*(8*r^4)^2/((r^2)^4*‖R Q q‖):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left NN (by positivity)) (by positivity)
    _≤16*Q^2*(8*r^4)^2/((r^2)^4*(r/8)^16):=
      div_le_div_of_nonneg_left (by positivity) DenPos Den
    _=(2:ℝ)^58*Q^2/(q^2+Q^2)^8:=by
      rw [←rho_sq Q q]
      change _=_
      change 16*Q^2*(8*r^4)^2/((r^2)^4*(r/8)^16)=(2:ℝ)^58*Q^2/(r^2)^8
      field_simp [r0.ne'] <;>ring
    _≤_:=by norm_num

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.rational_real_bound
