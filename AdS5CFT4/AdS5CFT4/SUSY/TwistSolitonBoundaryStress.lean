import AdS5CFT4.SUSY.TwistSolitonMetricJet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Actual extrinsic curvature readout for the spatial soliton flat
cutoff and standard volume counterterm. The boundary stress is
zero after the r⁴ conformal rescaling, because the leading metric
departure is r⁻⁶. This is a Brown–York classical readout, not an
assertion of full quantum vacuum degeneracy. -/
noncomputable section
open Real Filter Topology
namespace AdS5CFT4.SUSY.SpatialSoliton
def xx(r0 r:ℝ):ℝ:=r0^6/r^6
def kflat(L r0 r:ℝ):ℝ:=√(K L r0 r)/r
def kcirc(L r0 r:ℝ):ℝ:=DK L r0 r/(2*√(K L r0 r))
def flatBY(L r0 r:ℝ):ℝ:=3/L-2*kflat L r0 r-kcirc L r0 r
def circBY(L r0 r:ℝ):ℝ:=3/L-3*kflat L r0 r
theorem sqrtK{L r0 r:ℝ}(hL:0<L)(hr:0<r):
 √(K L r0 r)=r/L*√(f r0 r):=by
 unfold K
 rw [Real.sqrt_mul (by positivity),←div_pow,Real.sqrt_sq (div_nonneg hr.le hL.le)]
theorem read_flat{L r0 r:ℝ}(hL:0<L)(hr:0<r):
 kflat L r0 r=√(f r0 r)/L:=by
 rw [kflat,sqrtK hL hr]
 field_simp [hL.ne',hr.ne'] <;>ring
theorem read_circ{L r0 r:ℝ}(hL:0<L)(h0:0<r0)(hr:r0<r):
 kcirc L r0 r=(1+2*xx r0 r)/(L*√(f r0 r)):=by
 have HR:=lt_trans h0 hr
 have F:0<√(f r0 r):=Real.sqrt_pos.mpr (f_pos h0 hr)
 rw [kcirc,sqrtK hL HR]
 unfold DK xx
 field_simp [hL.ne',HR.ne',F.ne'] <;>ring
/-- Actual mixed extrinsic eigenvalues of the r=const hypersurface
with outward unit normal √K ∂r. -/
theorem extrinsic_diag{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r)(i:Fin 4):
 √(K L (r0 L Q) r)/2*dgDiag L r (K L (r0 L Q) r) (DK L (r0 L Q) r) i.castSucc/
  gDiag L r (K L (r0 L Q) r) i.castSucc=
 if i=3 then kcirc L (r0 L Q) r else kflat L (r0 L Q) r:=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have HR:=lt_trans H0 hr
 have HK:0<K L (r0 L Q) r:=by unfold K;exact mul_pos (by positivity) (f_pos H0 hr)
 have S:0<√(K L (r0 L Q) r):=Real.sqrt_pos.mpr HK
 fin_cases i<;>simp [gDiag,dgDiag,kflat,kcirc]
 all_goals
    field_simp [hL.ne',HR.ne',HK.ne',S.ne'] <;>ring_nf
 all_goals
    rw [Real.sq_sqrt HK.le];ring
theorem circ_exact{L r0 r:ℝ}(hL:0<L)(h0:0<r0)(hr:r0<r):
 circBY L r0 r=(3/L)*xx r0 r/(1+√(f r0 r)):=by
 have HR:=lt_trans h0 hr
 have HF:=f_pos h0 hr
 rw [circBY,read_flat hL HR]
 have E:(1-√(f r0 r))*(1+√(f r0 r))=xx r0 r:=by
  ring_nf
  rw [Real.sq_sqrt HF.le]
  unfold f xx;ring
 field_simp [hL.ne',show 1+√(f r0 r)≠0 by positivity]
 linear_combination E
theorem flat_relation{L r0 r:ℝ}(hL:0<L)(h0:0<r0)(hr:r0<r):
 flatBY L r0 r= -circBY L r0 r/√(f r0 r):=by
 have HR:=lt_trans h0 hr
 have HF:=f_pos h0 hr
 have S:0<√(f r0 r):=sqrt_pos.mpr HF
 rw [flatBY,circBY,read_flat hL HR,read_circ hL h0 hr]
 field_simp [hL.ne',S.ne']
 ring_nf
 rw [Real.sq_sqrt HF.le]
 unfold f xx
 ring
lemma xx_limit(r0:ℝ):Tendsto (xx r0) atTop (𝓝 0):=by
 have H:Tendsto (fun r:ℝ=>(r^6)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide:6≠0))
 change Tendsto (fun r:ℝ=>r0^6/r^6) atTop (𝓝 0)
 simpa [div_eq_mul_inv] using H.const_mul (r0^6)
lemma sqrt_f_limit(r0:ℝ):Tendsto (fun r=>√(f r0 r)) atTop (𝓝 1):=by
 have H: Tendsto (f r0) atTop (𝓝 1):=by
  change Tendsto (fun r:ℝ=>1-r0^6/r^6) atTop (𝓝 1)
  simpa [xx] using (tendsto_const_nhds (x:=(1:ℝ))).sub (xx_limit r0)
 simpa using H.sqrt
theorem circ_zero{L r0:ℝ}(hL:0<L)(h0:0<r0):
 Tendsto (fun r=>r^4*circBY L r0 r) atTop (𝓝 0):=by
 have H:=((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide:2≠0))).const_mul ((3/L)*r0^6))
 have D:Tendsto (fun r:ℝ=>1+√(f r0 r)) atTop (𝓝 (1+1)):=
  tendsto_const_nhds.add (sqrt_f_limit r0)
 have S:=H.div D (by norm_num: (1+1:ℝ)≠0)
 simp only [mul_zero,zero_div] at S
 apply S.congr'
 filter_upwards [eventually_gt_atTop r0] with r hr
 have HR:=lt_trans h0 hr
 rw [circ_exact hL h0 hr]
 simp only [Pi.div_apply,Function.comp_apply]
 unfold xx
 field_simp [hL.ne',HR.ne',show 1+√(f r0 r)≠0 by positivity] <;>ring
theorem flat_zero{L r0:ℝ}(hL:0<L)(h0:0<r0):
 Tendsto (fun r=>r^4*flatBY L r0 r) atTop (𝓝 0):=by
 have H:=((circ_zero hL h0).neg.div (sqrt_f_limit r0) one_ne_zero)
 simp only [neg_zero,zero_div] at H
 apply H.congr'
 filter_upwards [eventually_gt_atTop r0] with r hr
 rw [flat_relation hL h0 hr]
 simp only [Pi.div_apply]
 ring
#print axioms extrinsic_diag
#print axioms circ_zero
#print axioms flat_zero
end AdS5CFT4.SUSY.SpatialSoliton
