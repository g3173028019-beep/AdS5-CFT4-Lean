import AdS5CFT4.Gauge.MarginalFGPaneitz
import AdS5CFT4.Protected.TauBulkResponse
/-! Independent true on-shell radial boundary log and absolute
IIB marginal source normalization. The positive Euclidean
quadratic scalar action has outward UV flux −K L³ φΠ/2,
Π=z⁻³ v∂zφ. The true boundary cutoff log agrees with the local
Paneitz energy after the usual boundary divergence/Stokes
identity; scheme-local finite terms are not fixed. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG
open Real Filter Set
open scoped Topology
theorem true_profile_divided(s a b ell:ℝ):
    Tendsto (fun z=>(profile s a b ell z-s)/z^2) (𝓝[>] (0:ℝ)) (𝓝 a):=by
  simpa [pField] using actual_p_divided_limit (fun _=>s) (fun _=>a) (fun _=>b) (fun _=>ell) (0:Fin 4)
theorem true_flux_power_limit(a b ell v:ℝ):
    Tendsto (fun z=>z^2*flux a b ell v z) (𝓝[>] (0:ℝ)) (𝓝 (2*a)):=by
  have Z:=plain_square_limit
  have W:=(Z.const_mul (4*b+ell)).add (z2_log_zero.const_mul (4*ell))
  have T:=((W.add (Z.const_mul (2*a*v))).add ((Z.const_mul v).mul W)).const_add (2*a)
  simp only [mul_zero,zero_add,add_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  rw [true_flux_form zp0 a b ell v]
  field_simp [zp0.ne']
  <;>ring
theorem flux_finite_difference(a b ell v:ℝ):
    Tendsto (fun z=>flux a b ell v z-2*a/z^2-4*ell*log z) (𝓝[>] (0:ℝ))
      (𝓝 (4*b+ell+2*a*v)):=by
  have W:=((plain_square_limit.const_mul (v*(4*b+ell))).add (z2_log_zero.const_mul (4*v*ell))).const_add (4*b+ell+2*a*v)
  simp only [mul_zero,add_zero] at W
  apply W.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  rw [true_flux_form zp0 a b ell v];ring
theorem actual_boundary_log(s a b ell v:ℝ):
    Tendsto (fun z=>(profile s a b ell z*flux a b ell v z-2*a*s/z^2)/log z)
      (𝓝[>] (0:ℝ)) (𝓝 (4*s*ell)):=by
  have D: Tendsto (fun z=>profile s a b ell z*flux a b ell v z-2*a*s/z^2-4*s*ell*log z)
      (𝓝[>] (0:ℝ)) (𝓝 (2*a^2+s*(4*b+ell+2*a*v))):=by
    have T:=((true_profile_divided s a b ell).mul (true_flux_power_limit a b ell v)).add
      ((flux_finite_difference a b ell v).const_mul s)
    convert T using 1
    · funext z
      by_cases z0:z=0
      · subst z;simp [flux,profile]
      · field_simp [z0];ring
    · ring
  have I:Tendsto (fun z=>(log z)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0):=
    tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have T:=(D.mul I).const_add (4*s*ell)
  simp only [mul_zero,add_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with z zp zu
  have zp0:0<z:=zp
  have L:(log z)≠0:=(log_neg zp0 zu).ne
  field_simp [L]
  <;>ring
theorem actual_on_shell_log_coefficient(K L s a b ell v:ℝ):
    Tendsto (fun z=>(-(K*L^3/2)*(profile s a b ell z*flux a b ell v z-2*a*s/z^2))/log z)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*K*L^3*s*ell)):=by
  convert (actual_boundary_log s a b ell v).const_mul (-(K*L^3/2)) using 1
  · funext z;ring
  · ring
theorem actual_D3_Paneitz_normalization {gs α L G10 G5 b r:ℝ}
    (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hb:0<b)(hr:0<r)(N:ℕ)
    (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
    AdS5CFT4.Protected.Tau.tauKinetic L G10 b 0*L^3/8=(N:ℝ)^2/(64*π^2*b^2):=by
  rw [AdS5CFT4.Protected.Tau.reduced_kinetic hL h10 h5 hb eh]
  have D:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
  norm_num
  calc _=(π*L^3/(8*G5))/(16*π^2*b^2):=by field_simp [pi_ne_zero,h5.ne',hb.ne'];ring
    _=_:=by rw [D];ring
#print axioms actual_boundary_log
#print axioms actual_on_shell_log_coefficient
#print axioms actual_D3_Paneitz_normalization
end AdS5CFT4.Gauge.MarginalFG
