import AdS5CFT4.Localization.CircleImageKernel
/-! Actual open Euclidean straight Wilson line integrals for the
bulk quadratic scalar attachments, including the ordered half and
the two complementary domains around a fixed insertion. Genuine
improper integrals, with L1 from previously measured radial kernels. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.KonishiLine
def leg(r z t:ℝ):ℝ:=(r^2+(t-z)^2)⁻¹
def cumulative(r z t:ℝ):ℝ:=(arctan ((t-z)/r)+π/2)/r

theorem leg_i {r:ℝ}(R:0<r)(z:ℝ):Integrable (leg r z):=by
  have A:=CircleImageKernel.kernel_integrable (p:=1) le_rfl R
  apply (A.comp_sub_right z).congr
  filter_upwards with t
  unfold leg CircleImageKernel.kernel
  norm_num [Real.rpow_neg_one]
theorem leg_pos{r:ℝ}(R:0<r)(z t:ℝ):0<leg r z t:=by unfold leg;positivity

theorem cum_D{r:ℝ}(R:0<r)(z t:ℝ):HasDerivAt (cumulative r z) (leg r z t) t:=by
  have A:HasDerivAt (fun u:ℝ↦(u-z)/r) (1/r) t:=((hasDerivAt_id' t).sub_const z).div_const r
  have B:=(((hasDerivAt_arctan' ((t-z)/r)).comp t A).add_const (π/2)).div_const r
  convert B using 1
  · rfl
  · unfold leg
    have D:0<r^2+(t-z)^2:=by positivity
    have E:0<1+((t-z)/r)^2:=by positivity
    field_simp [R.ne',D.ne',E.ne'] <;> ring

theorem cum_top{r:ℝ}(R:0<r)(z:ℝ):Tendsto (cumulative r z) atTop (𝓝 (π/r)):=by
  have A:=((tendsto_atTop_add_const_right atTop (-z) tendsto_id).atTop_div_const R)
  have B:=((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp A).add_const (π/2)
  convert B.div_const r using 1
  · funext t;rfl
  · congr 1;ring
theorem cum_bot{r:ℝ}(R:0<r)(z:ℝ):Tendsto (cumulative r z) atBot (𝓝 0):=by
  have A:=((tendsto_atBot_add_const_right atBot (-z) tendsto_id).atBot_div_const R)
  have B:=((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp A).add_const (π/2)
  convert B.div_const r using 1
  · funext t;rfl
  · congr 1;ring

theorem full_line{r:ℝ}(R:0<r)(z:ℝ):(∫t:ℝ,leg r z t)=π/r:=by
  have H:=integral_of_hasDerivAt_of_tendsto (cum_D R z) (leg_i R z) (cum_bot R z) (cum_top R z)
  simpa using H
theorem left_line{r:ℝ}(R:0<r)(z t:ℝ):(∫u in Iio t,leg r z u)=cumulative r z t:=by
  rw [←integral_Iic_eq_integral_Iio]
  have H:=integral_Iic_of_hasDerivAt_of_tendsto' (a:=t) (fun u _↦cum_D R z u) (leg_i R z).integrableOn (cum_bot R z)
  simpa using H
theorem right_line{r:ℝ}(R:0<r)(z t:ℝ):(∫u in Ioi t,leg r z u)=π/r-cumulative r z t:=
  integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _↦cum_D R z u) (leg_i R z).integrableOn (cum_top R z)

theorem cum_bound{r:ℝ}(R:0<r)(z t:ℝ):|cumulative r z t|≤π/r:=by
  unfold cumulative
  rw [abs_of_nonneg (div_nonneg (by linarith [neg_pi_div_two_lt_arctan ((t-z)/r)]) R.le)]
  exact div_le_div_of_nonneg_right (by linarith [arctan_lt_pi_div_two ((t-z)/r)]) R.le
theorem ordered_i{r:ℝ}(R:0<r)(z:ℝ):Integrable (fun t↦leg r z t*cumulative r z t):=by
  apply ((leg_i R z).const_mul (π/r)).mono'
  · have A:Continuous (fun t:ℝ↦r^2+(t-z)^2):=by fun_prop
    have B:Continuous (leg r z):=A.inv₀ (fun t↦(show 0<r^2+(t-z)^2 by positivity).ne')
    exact (B.mul (show Continuous (cumulative r z) from by unfold cumulative;fun_prop)).aestronglyMeasurable
  · apply ae_of_all;intro t
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (leg_pos R z t)]
    exact (mul_le_mul_of_nonneg_left (cum_bound R z t) (leg_pos R z t).le).trans_eq (by ring)

theorem actual_ordered{r:ℝ}(R:0<r)(z:ℝ):
    (∫t:ℝ,leg r z t*(∫u in Iio t,leg r z u))=π^2/(2*r^2):=by
  simp_rw [left_line R z]
  have D(t:ℝ):HasDerivAt (fun u↦(cumulative r z u)^2/2) (leg r z t*cumulative r z t) t:=by
    convert ((cum_D R z t).pow 2).div_const 2 using 1 <;> simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one] <;> ring
  have B:=((cum_bot R z).pow 2).div_const 2
  have T:=((cum_top R z).pow 2).div_const 2
  have E:=integral_of_hasDerivAt_of_tendsto D (ordered_i R z) B T
  calc _=(π/r)^2/2-0^2/2:=E
       _=_:=by ring
theorem insertion_glue{r:ℝ}(R:0<r)(z t:ℝ):
    leg r z t*((∫u in Iio t,leg r z u)+(∫u in Ioi t,leg r z u))=(π/r)*leg r z t:=by
  rw [left_line R z,right_line R z];ring
#print axioms actual_ordered
#print axioms insertion_glue
end AdS5CFT4.Localization.KonishiLine
