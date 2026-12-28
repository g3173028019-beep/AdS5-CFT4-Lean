import AdS5CFT4.Perturbative.DefectHardSixGreen
import AdS5CFT4.Perturbative.WheelRadialPeriod

/-! Actual selected position propagator at zero tangential separation
and 0<a<b. Integrate p² times the true radial Green over positive
momentum. Extract the boundary a³ factor without splitting divergent
inverse-power terms. The regular mode's true positive integral gives
a global exponential polynomial majorant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectCorrelator.HardSix
open Real Set Filter MeasureTheory
open scoped Topology

def radialPoly(b p:ℝ):ℝ:=p^4+3*p^3/b+3*p^2/b^2
def tailDensity(b r p:ℝ):ℝ:=exp (-(r*p))*radialPoly b p
def scaledDensity(a b p:ℝ):ℝ:=tailDensity b b p*regularIntegral (p*a)/16

theorem radialPoly_nonneg(b p:ℝ)(B:0<b)(P:0≤p):0≤radialPoly b p:=by unfold radialPoly;positivity

theorem actual_scaled_kernel(p a b:ℝ)(P:0<p)(A:0<a)(B:a<b):
    p^2*green p a b/a^3=scaledDensity a b p:=by
  unfold green
  rw [if_neg (not_le.mpr B)]
  unfold right scaledDensity tailDensity radialPoly
  rw [actual_regular_integral (p*a) (mul_pos P A)]
  unfold decay mode
  simp only [neg_one_mul]
  field_simp [P.ne',A.ne',(A.trans B).ne']
  <;>ring

theorem tail_integral(b r:ℝ)(B:0<b)(R:0<r):
    IntegrableOn (tailDensity b r) (Ioi 0) ∧
    (∫p in Ioi 0,tailDensity b r p)=24/r^5+18/(b*r^4)+6/(b^2*r^3):=by
  obtain ⟨I4,V4⟩:=Wheel.tail_value R 4
  obtain ⟨I3,V3⟩:=Wheel.tail_value R 3
  obtain ⟨I2,V2⟩:=Wheel.tail_value R 2
  have E:(tailDensity b r)=(fun p=>Wheel.tailMoment r 4 p+
      (3/b)*Wheel.tailMoment r 3 p+(3/b^2)*Wheel.tailMoment r 2 p):=by
    funext p;unfold tailDensity radialPoly Wheel.tailMoment;ring
  have C:IntegrableOn (fun p=>Wheel.tailMoment r 4 p+(3/b)*Wheel.tailMoment r 3 p) (Ioi 0):=
    I4.add (I3.const_mul _)
  have D:IntegrableOn (fun p=>(3/b^2)*Wheel.tailMoment r 2 p) (Ioi 0):=I2.const_mul _
  have F:IntegrableOn (fun p=>(3/b)*Wheel.tailMoment r 3 p) (Ioi 0):=I3.const_mul _
  rw [E]
  refine ⟨C.add D,?_⟩
  rw [integral_add C D,integral_add I4 F,integral_const_mul,integral_const_mul,V4,V3,V2]
  norm_num
  field_simp [B.ne',R.ne'] <;>ring

theorem scaledDensity_cont(a b:ℝ):Continuous (scaledDensity a b):=by
  unfold scaledDensity tailDensity radialPoly
  exact ((by fun_prop:Continuous (fun p:ℝ=>exp (-(b*p))*(p^4+3*p^3/b+3*p^2/b^2))).mul
    (regularIntegral_cont.comp (by fun_prop))).div_const _

theorem scaledDensity_nonneg(a b p:ℝ)(A:0≤a)(B:0<b)(P:0≤p):
    0 ≤ scaledDensity a b p:=by
  have E:=regularIntegral_bounds (p*a) (mul_nonneg P A)
  have F:0≤regularIntegral (p*a):=(by positivity:0≤exp (-(p*a))*(16/15)).trans E.1
  unfold scaledDensity tailDensity
  exact div_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (radialPoly_nonneg b p B P)) F) (by norm_num)

theorem scaled_density_dom(a b p:ℝ)(A:0≤a)(B:0<b)(P:0≤p):
    scaledDensity a b p≤tailDensity b (b-a) p/15:=by
  have E:regularIntegral (p*a)≤exp (p*a)*(16/15):=(regularIntegral_bounds _ (mul_nonneg P A)).2
  unfold scaledDensity tailDensity
  have T:=mul_le_mul_of_nonneg_left E
    (mul_nonneg (exp_pos (-(b*p))).le (radialPoly_nonneg b p B P))
  apply (div_le_div_of_nonneg_right T (by norm_num:0≤(16:ℝ))).trans_eq
  rw [show -( (b-a)*p)= -(b*p)+p*a by ring,exp_add]
  ring

theorem scaledDensity_L1(a b:ℝ)(A:0<a)(B:a<b):
    IntegrableOn (scaledDensity a b) (Ioi 0):=by
  have I:IntegrableOn (fun p=>tailDensity b (b-a) p/15) (Ioi 0):=
    (tail_integral b (b-a) (A.trans B) (sub_pos.mpr B)).1.div_const 15
  apply I.mono' (scaledDensity_cont a b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
  rw [Real.norm_eq_abs,abs_of_nonneg (scaledDensity_nonneg a b p A.le (A.trans B) P.le)]
  exact scaled_density_dom a b p A.le (A.trans B) P.le

def radialPeriod(a b:ℝ):ℝ:=∫p in Ioi 0,p^2*green p a b

theorem actual_radial_scale(a b:ℝ)(A:0<a)(B:a<b):
    radialPeriod a b/a^3=∫p in Ioi 0,scaledDensity a b p:=by
  unfold radialPeriod
  rw [←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p P
  exact actual_scaled_kernel p a b P A B

#print axioms actual_scaled_kernel
#print axioms scaledDensity_L1
#print axioms actual_radial_scale
end AdS5CFT4.Perturbative.DefectCorrelator.HardSix
