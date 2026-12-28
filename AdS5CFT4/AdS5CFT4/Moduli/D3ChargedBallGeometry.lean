import AdS5CFT4.Moduli.D3ChargedThermo
import AdS5CFT4.Moduli.D3ThermalEntanglement
/-! Same-energy charged RN5 boundary ball. The charge term in
Poincaré lapse is ν z⁶, independently from the actual RN metric
and normalized Maxwell flux. A dilation of the real ball pulls
back the metric to μ R⁴,ν R⁶; its charge correction can thus be
isolated from quadratic thermal errors in a small-ball limit.
No unphysical pure-charge black brane is asserted to exist. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedBall
open HeatBall MeasureTheory Filter Set
open scoped BigOperators Topology Interval
def massP(L m:ℝ):ℝ:=m/L^6
def chargeP(L a:ℝ):ℝ:=a^2/(3*L^10)
def F(μ ν z:ℝ):ℝ:=1-μ*z^4+ν*z^6
def density(μ ν r z d:ℝ):ℝ:=W r z*Real.sqrt (1+d^2/F μ ν z)

theorem RN_poincare {L z:ℝ}(lp:0<L)(zp:0<z)(m a:ℝ):
    Charge.blackF L m a (L^2/z)=L^2/z^2*F (massP L m) (chargeP L a) z:=by
  unfold Charge.blackF massP chargeP F
  field_simp [lp.ne',zp.ne']
  <;>ring
theorem spatial_pullback {L z:ℝ}(lp:0<L)(zp:0<z)(m a dxdy dz ez:ℝ)
    (hp:0<F (massP L m) (chargeP L a) z):
    ((L^2/z)^2/L^2)*dxdy+
      ((-L^2/z^2)*dz)*((-L^2/z^2)*ez)/Charge.blackF L m a (L^2/z)=
      L^2/z^2*(dxdy+dz*ez/F (massP L m) (chargeP L a) z):=by
  rw [RN_poincare lp zp]
  field_simp [lp.ne',zp.ne',hp.ne']
  <;>ring
theorem physical_dilation {L R z:ℝ}(lp:0<L)(Rp:0<R)(zp:0<z)(μ ν dxdy dz ez:ℝ):
    L^2/(R*z)^2*(R^2*dxdy+(R*dz)*(R*ez)/F μ ν (R*z))=
      L^2/z^2*(dxdy+dz*ez/F (μ*R^4) (ν*R^6) z):=by
  have eq:F μ ν (R*z)=F (μ*R^4) (ν*R^6) z:=by unfold F;ring
  rw [eq]
  field_simp [Rp.ne',zp.ne'] <;>ring

theorem actual_graph_density {L z μ ν:ℝ}(lp:0<L)(zp:0<z)(hp:0<F μ ν z)
    (r:ℝ)(g:BallSpace):
    r^2*Real.sqrt (cartesianBallGram L z ((Real.sqrt (F μ ν z))⁻¹ • g)).det=
      L^3*density μ ν r z ‖g‖:=by
  have h:=Real.sqrt_pos.mpr hp
  rw [cartesian_graph_jacobian lp zp,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h]
  unfold density W
  rw [mul_pow,inv_pow,Real.sq_sqrt hp.le]
  ring

theorem neutral_density(μ r z d:ℝ):density μ 0 r z d=heatDensity μ r z d:=by
  unfold density F heatDensity;simp
theorem F_positive {μ ν z M:ℝ}(hμ:0≤μ)(hν:0≤ν)(hz:0≤z)(hzM:z≤M)(hsmall:μ*M^4≤1/2):
    1/2≤F μ ν z:=by
  have h:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzM 4) hμ
  unfold F
  linarith [mul_nonneg hν (pow_nonneg hz 6)]
theorem density_charge_monotone {μ ν γ r z d:ℝ}(zp:0<z)
    (hγ:ν≤γ)(hp:0<F μ ν z):
    density μ γ r z d≤density μ ν r z d:=by
  have h:F μ ν z≤F μ γ z:=by unfold F;linarith [mul_le_mul_of_nonneg_right hγ (pow_nonneg zp.le 6)]
  unfold density
  apply mul_le_mul_of_nonneg_left _ (by unfold W;positivity)
  apply Real.sqrt_le_sqrt
  simpa [add_comm] using add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg d) hp h) 1

/-- Same physical Brown–York energy, independently of the charge,
for any a₁,a₂ at fixed original mass m. -/
theorem same_energy {L G:ℝ}(lp:0<L)(Gp:0<G)(m a₁ a₂:ℝ):
    Tendsto (fun u=>Charge.chargedBY L G (Charge.blackF L m a₁) u .t .t) atTop (𝓝 (3*m/(16*Real.pi*G*L^3))) ∧
    Tendsto (fun u=>Charge.chargedBY L G (Charge.blackF L m a₂) u .t .t) atTop (𝓝 (3*m/(16*Real.pi*G*L^3))):=
  ⟨(Charge.charged_BY_UV lp Gp m a₁ 0).1,(Charge.charged_BY_UV lp Gp m a₂ 0).1⟩
#print axioms spatial_pullback
#print axioms physical_dilation
#print axioms actual_graph_density
#print axioms same_energy
end AdS5CFT4.Moduli.ChargedBall
