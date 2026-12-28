import AdS5CFT4.Moduli.D3Flux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.SourceDimension
open Real MeasureTheory Set Metric Filter
open scoped BigOperators Topology ENNReal
abbrev E(n:ℕ):=EuclideanSpace ℝ (Fin n)
/-- Actual perpendicular Cartesian direct sum six transverse spatial
coordinates for planar ball positive sources and normal observer. -/
def sep{n m:ℕ}(x:E n)(u:E m)(z:ℝ):EuclideanSpace ℝ (Fin n⊕Fin m):=
 WithLp.toLp 2 (Sum.elim (fun i=>-x i) (fun j=>z*u j))
lemma actual_dist{n m:ℕ}(x:E n)(u:E m)(un:‖u‖=1)(z:ℝ):
 ‖sep x u z‖^2=z^2+‖x‖^2:=by
 rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq x]
 change (∑ i:Fin n⊕Fin m,(Sum.elim (fun j=>-x j) (fun j=>z*u j) i)^2)=z^2+∑j:Fin n,(x j)^2
 rw [Fintype.sum_sum_type]
 simp only [Sum.elim_inl,Sum.elim_inr,neg_sq,mul_pow,←Finset.mul_sum]
 rw [←EuclideanSpace.real_norm_sq_eq u,un,one_pow,mul_one]
 ring
def green(n:ℕ)(R z:ℝ):ℝ:=∫x in ball (0:E n) R,1/(z^2+‖x‖^2)^2
def radial(n:ℕ)(R z:ℝ):ℝ:=∫r in (0:ℝ)..R,r^(n-1)/(z^2+r^2)^2
/-- Genuine normalized polar Lebesgue ball integration. -/
theorem actual_ball_radial(n:ℕ)(np:0<n)(R z:ℝ)(Rp:0<R):
 green n R z=(n:ℝ)*(volume:Measure (E n)).real (ball 0 1)*radial n R z:=by
 letI : Nontrivial (E n):=Module.nontrivial_of_finrank_pos (R:=ℝ) (by simpa [E] using np)
 let φ:ℝ→ℝ:=fun r=>1/(z^2+r^2)^2
 unfold green radial
 rw [←integral_indicator measurableSet_ball]
 have A:(ball (0:E n) R).indicator (fun x:E n=>1/(z^2+‖x‖^2)^2)=(fun x:E n=>(Iio R).indicator φ ‖x‖):=by
   funext x;by_cases h:‖x‖<R <;>simp [φ,h,Metric.mem_ball,dist_zero_right]
 rw [A,integral_fun_norm_addHaar (volume:Measure (E n)) (indicator (Iio R) φ)]
 simp only [show Module.finrank ℝ (E n)=n by simp [E],nsmul_eq_mul,smul_eq_mul]
 have B:(fun r:ℝ=>r^(n-1)*(Iio R).indicator φ r)=(Iio R).indicator (fun r=>r^(n-1)/(z^2+r^2)^2):=by
   funext r;by_cases h:r<R <;>simp [φ,h,div_eq_mul_inv]
 rw [B,setIntegral_indicator measurableSet_Iio,show Ioi (0:ℝ)∩Iio R=Ioo 0 R by rfl,←integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Rp.le]
 ring
lemma unit2:(volume:Measure (E 2)).real (ball 0 1)=π:=by
 rw [Measure.real,EuclideanSpace.volume_ball_fin_two]
 simp [ENNReal.toReal_ofReal pi_nonneg]
lemma unit3:(volume:Measure (E 3)).real (ball 0 1)=4*π/3:=by
 rw [Measure.real,EuclideanSpace.volume_ball_fin_three]
 norm_num [ENNReal.toReal_ofReal (show 0≤π*4/3 by positivity)]
 ring
def prim2(z r:ℝ):ℝ:= -1/(2*(z^2+r^2))
def prim3(z r:ℝ):ℝ:=arctan (r/z)/(2*z)-r/(2*(z^2+r^2))
lemma prim2_jet {z:ℝ}(zp:0<z)(r:ℝ):HasDerivAt (prim2 z) (r/(z^2+r^2)^2) r:=by
 have H:0<z^2+r^2:=add_pos_of_pos_of_nonneg (sq_pos_of_pos zp) (sq_nonneg _)
 unfold prim2
 apply ((hasDerivAt_const r (-1:ℝ)).div (((hasDerivAt_pow 2 r).const_add (z^2)).const_mul 2) (by positivity:2*(z^2+r^2)≠0)).congr_deriv
 field_simp [H.ne'] <;>ring
lemma prim3_jet {z:ℝ}(zp:0<z)(r:ℝ):HasDerivAt (prim3 z) (r^2/(z^2+r^2)^2) r:=by
 have H:0<z^2+r^2:=add_pos_of_pos_of_nonneg (sq_pos_of_pos zp) (sq_nonneg _)
 have A:HasDerivAt (fun r:ℝ=>arctan (r/z)) ((1+(r/z)^2)⁻¹*(1/z)) r:=by
   simpa [Function.comp_def] using (hasDerivAt_arctan (r/z)).comp r ((hasDerivAt_id' r).div_const z)
 have B:HasDerivAt (fun r:ℝ=>r/(2*(z^2+r^2))) _ r:=(hasDerivAt_id' r).div (((hasDerivAt_pow 2 r).const_add (z^2)).const_mul 2) (by positivity)
 unfold prim3
 apply ((A.div_const (2*z)).sub B).congr_deriv
 field_simp [zp.ne',H.ne',show 1+(r/z)^2≠0 by positivity] <;>ring
lemma radial2 {R z:ℝ}(zp:0<z):radial 2 R z=1/(2*z^2)-1/(2*(z^2+R^2)):=by
 have C:Continuous (fun r:ℝ=>r/(z^2+r^2)^2):=by
   have Z:0<z^2:=sq_pos_of_pos zp
   fun_prop (disch:=intro x; positivity)
 unfold radial
 simp only [show (2:ℕ)-1=1 by decide,pow_one]
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>prim2_jet zp r) (C.intervalIntegrable 0 R)]
 unfold prim2;norm_num;field_simp [zp.ne',show z^2+R^2≠0 by positivity] <;> ring
lemma radial3 {R z:ℝ}(zp:0<z):radial 3 R z=arctan (R/z)/(2*z)-R/(2*(z^2+R^2)):=by
 have C:Continuous (fun r:ℝ=>r^2/(z^2+r^2)^2):=by
   have Z:0<z^2:=sq_pos_of_pos zp
   fun_prop (disch:=intro x; positivity)
 unfold radial
 change (∫r in (0:ℝ)..R,r^2/(z^2+r^2)^2)=_
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>prim3_jet zp r) (C.intervalIntegrable 0 R)]
 simp [prim3]
def H2(ρ R z:ℝ):ℝ:=ρ*π*(1/z^2-1/(z^2+R^2))
def H3(ρ R z:ℝ):ℝ:=2*ρ*π*(arctan (R/z)/z-R/(z^2+R^2))
lemma actual_H2(ρ:ℝ){R z:ℝ}(Rp:0<R)(zp:0<z):ρ*green 2 R z=H2 ρ R z:=by
 rw [actual_ball_radial 2 (by norm_num) R z Rp,unit2,radial2 zp]
 unfold H2;norm_num;field_simp [zp.ne',show z^2+R^2≠0 by positivity] <;> ring
lemma actual_H3(ρ:ℝ){R z:ℝ}(Rp:0<R)(zp:0<z):ρ*green 3 R z=H3 ρ R z:=by
 rw [actual_ball_radial 3 (by norm_num) R z Rp,unit3,radial3 zp]
 unfold H3;norm_num;field_simp [zp.ne',show z^2+R^2≠0 by positivity] <;> ring
lemma H2_lower {ρ R z:ℝ}(p:0<ρ)(zp:0<z)(zr:z≤R):ρ*π/(2*z^2)≤H2 ρ R z:=by
 have Z:0<z^2:=sq_pos_of_pos zp
 have D:0<z^2+R^2:=by positivity
 have G:z^2≤R^2:=pow_le_pow_left₀ zp.le zr _
 unfold H2
 have K:ρ*π/(2*z^2)≤ρ*π*(1/z^2-1/(z^2+R^2)):=by
   field_simp [Z.ne',D.ne'] <;>
   nlinarith [mul_nonneg (mul_nonneg p.le pi_nonneg) (sub_nonneg.mpr G)]
 exact K
lemma H3_upper {ρ R z:ℝ}(p:0<ρ)(Rp:0<R)(zp:0<z):H3 ρ R z≤ρ*π^2/z:=by
 have H:=div_le_div_of_nonneg_right (arctan_lt_pi_div_two (R/z)).le zp.le
 have J:0≤R/(z^2+R^2):=by positivity
 have K:=mul_le_mul_of_nonneg_left (show arctan (R/z)/z-R/(z^2+R^2)≤(π/2)/z by linarith) (by positivity:0≤2*ρ*π)
 unfold H3
 calc _≤2*ρ*π*((π/2)/z):=K
      _=_:=by ring
/-- Physical D3 normal optical coefficient √H from actual warped
metric, dimensional support threshold. -/
theorem optical2_log {ρ R lo hi:ℝ}(p:0<ρ)(lp:0<lo)(lh:lo≤hi)(hR:hi≤R):
 sqrt (ρ*π/2)*log (hi/lo)≤∫z in lo..hi,sqrt (H2 ρ R z):=by
 have C:ContinuousOn (fun z:ℝ=>sqrt (H2 ρ R z)) (Icc lo hi):=by
   unfold H2;fun_prop (disch:=intro x hx;have x0:0<x:=lp.trans_le hx.1;positivity)
 have D:ContinuousOn (fun z:ℝ=>sqrt (ρ*π/2)*z⁻¹) (Icc lo hi):=by
   fun_prop (disch:=intro x hx;exact (lp.trans_le hx.1).ne')
 rw [←integral_inv_of_pos lp (lp.trans_le lh),←intervalIntegral.integral_const_mul]
 apply intervalIntegral.integral_mono_on lh (D.intervalIntegrable_of_Icc lh) (C.intervalIntegrable_of_Icc lh)
 intro z hz
 have zp:=lp.trans_le hz.1
 have H:=sqrt_le_sqrt (H2_lower p zp (hz.2.trans hR))
 rw [show ρ*π/(2*z^2)=(ρ*π/2)/z^2 by ring,Real.sqrt_div (by positivity:0≤ρ*π/2),Real.sqrt_sq zp.le] at H
 simpa [div_eq_mul_inv] using H
theorem optical3_integrable {ρ R:ℝ}(p:0<ρ)(Rp:0<R):IntervalIntegrable (fun z=>sqrt (H3 ρ R z)) volume 0 R:=by
 have C:Measurable (fun z:ℝ=>sqrt (H3 ρ R z)):=by unfold H3;fun_prop
 have A:IntervalIntegrable (fun z:ℝ=>z^(-1/2:ℝ)) volume 0 R:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
 have I:IntegrableOn (fun z:ℝ=>sqrt (ρ*π^2)*z^(-1/2:ℝ)) (Ioc 0 R):=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le Rp.le).mp A).const_mul _
 apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Rp.le).mpr
 apply I.mono' C.aestronglyMeasurable
 filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
 rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
 have J:=sqrt_le_sqrt (H3_upper p Rp hz.1)
 rw [Real.sqrt_div (by positivity:0≤ρ*π^2)] at J
 have E:(sqrt z)⁻¹=z^(-1/2:ℝ):=by rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hz.1.le,←Real.sqrt_eq_rpow]
 simpa only [div_eq_mul_inv,E] using J
#print axioms actual_dist
#print axioms actual_ball_radial
#print axioms actual_H2
#print axioms actual_H3
#print axioms optical2_log
#print axioms optical3_integrable
end AdS5CFT4.Moduli.SourceDimension
