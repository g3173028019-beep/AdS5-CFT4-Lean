import AdS5CFT4.Localization.MixedF1Outer
/-! The second Feynman integral of the original trace-Hessian vertex
has a regular positive integrand (no singular endpoint after cancellation). -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.MixedF1

def outer4(r a u:ℝ):ℝ:=sqrt u/((width r a u)^2*sqrt (width r a u))
def primOuter4(r a u:ℝ):ℝ:=2*u*sqrt u/(3*(r^2+a^2)*width r a u*sqrt (width r a u))
theorem outer4_normal{r:ℝ}(R:0<r)(a:ℝ){u:ℝ}(U:u∈Ioo 0 1):
    u^3/((mass r a u)^2*sqrt (mass r a u))=outer4 r a u:=by
  have W:=width_pos R a U.2.le
  unfold outer4
  change u^3/((u*width r a u)^2*sqrt (u*width r a u))=_
  rw [sqrt_mul U.1.le]
  field_simp [U.1.ne',(sqrt_pos.mpr U.1).ne',W.ne',(sqrt_pos.mpr W).ne']
  rw [sq_sqrt U.1.le]
theorem outer4_D{r:ℝ}(R:0<r)(a:ℝ){u:ℝ}(U:u∈Ioo 0 1):
    HasDerivAt (primOuter4 r a) (outer4 r a u) u:=by
  have W:=width_pos R a U.2.le
  have A:0<r^2+a^2:=by positivity
  have D:HasDerivAt (width r a) (-a^2) u:=by
    unfold width
    convert (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).mul_const (a^2)).const_add (r^2) using 1 <;> ring
  have E:=((hasDerivAt_id' u).const_mul 2).mul ((hasDerivAt_id' u).sqrt U.1.ne')
  have J:0<3*(r^2+a^2)*width r a u*sqrt (width r a u):=by positivity
  convert E.div (((D.const_mul (3*(r^2+a^2))).mul (D.sqrt W.ne'))) J.ne' using 1
  · rfl
  · unfold outer4
    simp only [Pi.mul_apply, id_eq, one_mul]
    field_simp [(sqrt_pos.mpr U.1).ne',(sqrt_pos.mpr W).ne',A.ne',W.ne']
    rw [sq_sqrt U.1.le,sq_sqrt W.le]
    unfold width;ring
theorem outer4_i{r:ℝ}(R:0<r)(a:ℝ):IntegrableOn (outer4 r a) (Ioo 0 1):=by
  apply IntegrableOn.mono_set _ Ioo_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  have C:Continuous (width r a):=by unfold width;fun_prop
  exact continuous_sqrt.continuousOn.div ((C.pow 2).mul (continuous_sqrt.comp C)).continuousOn (fun u H↦by have :=width_pos R a H.2;positivity)
theorem outer4_actual{r:ℝ}(R:0<r)(a:ℝ):
    (∫u:ℝ in Ioo 0 1,outer4 r a u)=2/(3*r^3*(r^2+a^2)):=by
  have A:0<r^2+a^2:=by positivity
  have C:Continuous (width r a):=by unfold width;fun_prop
  have H(u:ℝ)(U:u≤1):ContinuousAt (primOuter4 r a) u:=by
    have W:=width_pos R a U
    exact (((continuous_const.mul continuous_id).mul continuous_sqrt).continuousAt.div
      (((C.const_mul (3*(r^2+a^2))).mul (continuous_sqrt.comp C))).continuousAt
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) A.ne') W.ne') (sqrt_pos.mpr W).ne'))
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have E:IntervalIntegrable (outer4 r a) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact outer4_i R a
  have B:= (H 0 (by norm_num)).continuousWithinAt (s:=Ioi 0)
  have T:= (H 1 le_rfl).continuousWithinAt (s:=Iio 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one (fun u U↦outer4_D R a U) E B T]
  unfold primOuter4 width
  norm_num
  rw [sqrt_sq R.le];ring
#print axioms outer4_D
#print axioms outer4_actual
end AdS5CFT4.Localization.MixedF1
