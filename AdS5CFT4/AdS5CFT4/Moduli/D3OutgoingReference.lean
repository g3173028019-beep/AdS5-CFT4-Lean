import AdS5CFT4.Moduli.D3FreeJostWave

/-! Control of the second asymptotic plane-wave datum. The half-power
integral produced by differentiating the Jost representation is
subleading against x^(3/2), so both physical Cauchy components are
normalized at spatial infinity. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Jost
open Complex Real Set Filter MeasureTheory
open scoped Topology
def b0:ℝ:=∫t in Ioi (0:ℝ),base t
def b1:ℝ:=∫t in Ioi (0:ℝ),base t*t
theorem baseInt:IntegrableOn base (Ioi 0):=native_integrable p (by norm_num[p])

theorem baset_int:IntegrableOn (fun t↦base t*t) (Ioi 0):=by
  apply (native_integrable (p+1) (by norm_num [p])).congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  simp [base,Real.rpow_add ht];ring
theorem half_bound {x:ℝ}(hx:0<x):‖J (1/2) x‖≤(1+2*x)*b0+b1 :=by
  have point(t:ℝ)(ht:0<t):‖factor (1/2) x t‖≤(1+2*x)*base t+base t*t :=by
    have u:‖axis x t‖≤2*x+t:=by
      apply (norm_add_le _ _).trans_eq
      simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos ht]
    have sq:‖axis x t‖^(1/2:ℝ)≤1+‖axis x t‖:=by
      by_cases h:‖axis x t‖≤1
      · exact (Real.rpow_le_one (norm_nonneg _) h (by norm_num)).trans (by linarith [norm_nonneg (axis x t)])
      · have q:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num : (1/2:ℝ)≤1)
        rw [Real.rpow_one] at q;linarith
    simp only [factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (base_pos ht.le),Complex.norm_cpow_real]
    have br:‖axis x t‖^(1/2:ℝ)≤1+2*x+t:=by linarith
    nlinarith [mul_le_mul_of_nonneg_left br (base_pos ht.le)]
  have bi:=baseInt.const_mul (1+2*x)
  have major:IntegrableOn (fun t↦(1+2*x)*base t+base t*t) (Ioi 0):=bi.add baset_int
  have integ:=factor_integrable (q:=1/2) hx (by norm_num) (by norm_num)
  apply (norm_integral_le_integral_norm _).trans
  have cmp:=setIntegral_mono_on integ.norm major measurableSet_Ioi (fun t ht↦point t ht)
  rw [integral_add bi baset_int,integral_const_mul] at cmp;exact cmp

theorem half_small:Tendsto (fun x:ℝ↦J (1/2) x/((x^p:ℝ):ℂ)) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have neg(q:ℝ)(hq:0<q):Tendsto (fun x:ℝ↦x^(-q)) atTop (𝓝 0):=
    tendsto_rpow_neg_atTop hq
  have bound:Tendsto (fun x:ℝ↦x^(-p)*(b0+b1)+2*b0*x^(-(1/2:ℝ))) atTop (𝓝 0):=by
    simpa using ((neg p (by norm_num [p])).mul_const (b0+b1)).add ((neg _ (by norm_num :0<(1/2:ℝ))).const_mul (2*b0))
  apply squeeze_zero' (.of_forall fun x↦norm_nonneg _) _ bound
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx _)]
  have eq:1/x^p=x^(-p):=by rw [Real.rpow_neg hx.le,one_div]
  have mul:x*x^(-p)=x^(-(1/2:ℝ)):=by rw [show (-(1/2):ℝ)=1+-p by norm_num[p],Real.rpow_add hx,Real.rpow_one]
  have b:=div_le_div_of_nonneg_right (half_bound hx) (Real.rpow_pos_of_pos hx p).le
  apply b.trans_eq
  rw [div_eq_mul_one_div,eq,←mul];ring

theorem outgoing_slope:
    Tendsto (fun x:ℝ↦ freeV x/(phase x*((x^p:ℝ):ℂ))) atTop (𝓝 I) :=by
  have z:=(outgoing_amplitude.const_mul I).add ((half_small.const_mul (3:ℂ)).div_const (Z:ℂ))
  simp only [mul_one,mul_zero,zero_div,add_zero] at z
  apply z.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have n:phase x≠0:=Complex.exp_ne_zero _
  have w:((x^p:ℝ):ℂ)≠0:=by exact_mod_cast (Real.rpow_pos_of_pos hx p).ne'
  have zz:(Z:ℂ)≠0:=by exact_mod_cast positive_Z.ne'
  simp only [freeG,freeV,Jp];field_simp <;>ring

#print axioms outgoing_slope
end AdS5CFT4.Moduli.Absorb.Jost
