import AdS5CFT4.Gauge.JanusDisplacementShape
/-! Absolute D3 response in the same original boundary coordinates.
The ordinary weak real-dilaton jump δφ corresponds to δb=−bδφ,
not to a chosen arbitrary normalized interface primary. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusDisplacement
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Tau Real Filter Set
open scoped Topology
abbrev E3:=E 3
def pack(s:ℝ)(x:E3):E4:=WithLp.toLp 2 ![s,x 0,x 1,x 2]
theorem actual_dist(s t:ℝ)(x y:E3):dist (pack s x) (pack t y)^2=(s-t)^2+dist x y^2:=by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  simp [pack,Fin.sum_univ_four,Fin.sum_univ_three];ring
theorem original_separated_flux (L G10 b:ℝ)(s t:ℝ){x y:E3}(hxy:x≠y):
    Tendsto (fun z=>L^3*tauKinetic L G10 b 0*flux 4 z (dist (pack s x) (pack t y)^2))
      (𝓝[>] (0:ℝ)) (𝓝 (kernel (scalarResponseCoefficient L G10 b 0) (dist x y) s t)):=by
  have D:0<dist x y:=dist_pos.mpr hxy
  have hn:pack s x≠pack t y:=by
    intro H
    have J:=actual_dist s t x y
    rw [H,dist_self,zero_pow (by decide:2≠0)] at J
    nlinarith
  have H:=scalar_separated_response L G10 b 0 (pack s x) (pack t y) hn
  norm_num at H
  rw [show (dist (pack s x) (pack t y):ℝ)^8=
    (dist (pack s x) (pack t y)^2)^4 by ring,actual_dist] at H
  unfold kernel
  rw [actual_dist]
  rw [add_comm ((dist x y)^2) ((s-t)^2)]
  exact H
theorem actual_dilaton_jump {b φ:ℝ}(hb:0<b):
    HasDerivAt (fun e=>b*exp (-e*φ)) (-b*φ) 0:=by
  convert (((hasDerivAt_id' (0:ℝ)).neg.mul_const φ).exp.const_mul b) using 1 <;>simp [mul_comm,mul_left_comm,mul_assoc] <;>ring
theorem actual_planar_displacement {gs α L G10 G5 b r:ℝ}
    (hg:0<gs)(ha:0<α)(hl:0<L)(h10:0<G10)(h5:0<G5)(hb:0<b)(hr:0<r)
    (N:ℕ)
    (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)
    {x y:E3}(hxy:x≠y)(φ h k:ℝ):
    Tendsto (fun e:ℝ=>(-b*φ)^2*pairStrip (scalarResponseCoefficient L G10 b 0) (dist x y) (e*h) (e*k)/e^2)
      (𝓝[≠] (0:ℝ)) (𝓝 ((3*(N:ℝ)^2*φ^2/π^4)*h*k/dist x y^8)):=by
  have H:=marginal_real_coefficient hg ha hl h10 h5 hb hr N quantized iib eh
  rw [H]
  have P:0≤3*(N:ℝ)^2/(π^4*b^2):=by positivity
  convert actual_shape_mixed (dist_pos.mpr hxy) P (-b*φ) h k using 2
  field_simp [hb.ne',pi_ne_zero,(dist_pos.mpr hxy).ne'] <;>ring
#print axioms actual_dist
#print axioms original_separated_flux
#print axioms actual_dilaton_jump
#print axioms actual_planar_displacement
end AdS5CFT4.Gauge.JanusDisplacement
