import AdS5CFT4.Gauge.CCLPPageMetric
/-! Original electric Gauss integrand in the fixed (t,r,θ,φ,ψ)
orientation. A=√3q E/ρ², true radial derivative, both original
inverse metric factors and determinant volume are retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real Matrix
open scoped Topology BigOperators
def radialField(a b q r s:ℝ)(j:Ang):ℝ:=deriv (fun u=>Aform a b q (u^2) s (unit j)) r
def fieldBar(a b q s y:ℝ)(j:Ang):ℝ:= -2*sqrt 3*q*electricForm a b s (unit j)/(rhoBar a b s y)^2
def rawElectric(a b m q r s:ℝ):ℝ:=
    sqrt (-(rho a b (r^2) s/deltaR a b m q r)*(metricTangent a b m q (r^2) s).det)*
    (deltaR a b m q r/rho a b (r^2) s)*
    ∑ j:Ang,(metricTangent a b m q (r^2) s)⁻¹ 0 j*radialField a b q r s j
def electricBar(a b m q s y:ℝ):ℝ:=
    sqrt (-(rhoBar a b s y/radBar a b m q y)*(metricBar a b m q s y).det)*
    (radBar a b m q y/rhoBar a b s y)*
    ∑ j:Ang,(metricBar a b m q s y)⁻¹ 0 j*fieldBar a b q s y j
theorem actual_field_jet {a b q r s:ℝ}(R:rho a b (r^2) s≠0)(j:Ang):
    HasDerivAt (fun u=>Aform a b q (u^2) s (unit j))
      (-2*r*sqrt 3*q*electricForm a b s (unit j)/(rho a b (r^2) s)^2) r:=by
  have H:HasDerivAt (fun u=>rho a b (u^2) s) (2*r) r:=by
    unfold rho
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using ((hasDerivAt_pow 2 r).add_const (a^2*(1-s))).add_const (b^2*s)
  unfold Aform
  convert (H.inv R).const_mul (sqrt 3*q*electricForm a b s (unit j)) using 1
  · ext u;rw [Pi.inv_apply];ring
  · ring
theorem radial_field_scale {a b q r s:ℝ}(rp:0<r)(R:rho a b (r^2) s≠0)(j:Ang):
    radialField a b q r s j=r*((r^2)⁻¹)^2*fieldBar a b q s ((r^2)⁻¹) j:=by
  unfold radialField fieldBar
  rw [(actual_field_jet R j).deriv]
  have H:rhoBar a b s (r^2)⁻¹=rho a b (r^2) s/r^2:=by unfold rhoBar rho;field_simp [rp.ne'];ring
  rw [H]
  field_simp [rp.ne',R]
  <;>ring
theorem inverse_and_volume_scale {a b m q r s:ℝ}(rp:0<r)(R:rho a b (r^2) s≠0)(D:deltaR a b m q r≠0)
    (N:(metricTangent a b m q (r^2) s).det≠0):
    (metricTangent a b m q (r^2) s)⁻¹=(r^2)⁻¹ •(metricBar a b m q s ((r^2)⁻¹))⁻¹∧
    sqrt (-(rho a b (r^2) s/deltaR a b m q r)*(metricTangent a b m q (r^2) s).det)=
      r^3*sqrt (-(rhoBar a b s ((r^2)⁻¹)/radBar a b m q ((r^2)⁻¹))*(metricBar a b m q s ((r^2)⁻¹)).det):=by
  obtain ⟨M,T⟩:=actual_rescaling (m:=m) (q:=q) rp R
  letI:Invertible ((r^2)⁻¹:ℝ):=invertibleOfNonzero (inv_ne_zero (pow_ne_zero _ rp.ne'))
  constructor
  · rw [M,Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr N),invOf_eq_inv,inv_inv,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ rp.ne'),one_smul]
  · have H:rhoBar a b s (r^2)⁻¹=rho a b (r^2) s/r^2:=by unfold rhoBar rho;field_simp [rp.ne'];ring
    have HB:rhoBar a b s (r^2)⁻¹≠0:=by rw [H];exact div_ne_zero R (pow_ne_zero _ rp.ne')
    have G:radBar a b m q (r^2)⁻¹≠0:=by intro E;rw [E,zero_div] at T;exact (div_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ rp.ne')) D) R) T.symm
    have U:rhoBar a b s (r^2)⁻¹/radBar a b m q (r^2)⁻¹=
      r^2*rho a b (r^2) s/deltaR a b m q r:=by
      apply (eq_div_iff D).mpr
      field_simp [G,R,HB,pow_ne_zero _ rp.ne'] at T ⊢
      linear_combination -T
    rw [M,det_smul]
    norm_num [Fintype.card_fin]
    rw [U]
    have E: -(rho a b (r^2) s/deltaR a b m q r*(metricTangent a b m q (r^2) s).det)=
      (r^3)^2*(-(r^2*rho a b (r^2) s/deltaR a b m q r*(((r^2)^4)⁻¹*(metricTangent a b m q (r^2) s).det))):=by
      field_simp [rp.ne',D] <;>ring
    rw [E,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
theorem actual_gauss_integrand {a b m q r s:ℝ}(rp:0<r)(R:rho a b (r^2) s≠0)(D:deltaR a b m q r≠0)
    (N:(metricTangent a b m q (r^2) s).det≠0):
    rawElectric a b m q r s=electricBar a b m q s ((r^2)⁻¹):=by
  obtain ⟨I,V⟩:=inverse_and_volume_scale rp R D N
  obtain ⟨_,T⟩:=actual_rescaling (m:=m) (q:=q) rp R
  unfold rawElectric electricBar
  rw [V,I,T]
  simp_rw [radial_field_scale rp R,Matrix.smul_apply,smul_eq_mul]
  have S: (∑ j:Ang,((r^2)⁻¹*(metricBar a b m q s (r^2)⁻¹)⁻¹ 0 j)*
          (r*((r^2)⁻¹)^2*fieldBar a b q s (r^2)⁻¹ j)) =
      (r*((r^2)⁻¹)^3)*(∑j:Ang,(metricBar a b m q s (r^2)⁻¹)⁻¹ 0 j*fieldBar a b q s (r^2)⁻¹ j):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  rw [S]
  field_simp [rp.ne',R]
  <;>ring
#print axioms actual_field_jet
#print axioms actual_gauss_integrand
end AdS5CFT4.Gauge.CCLP
