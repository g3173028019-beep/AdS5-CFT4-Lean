import AdS5CFT4.Gauge.MagneticPhotonEquation
import AdS5CFT4.Gauge.MagneticPhotonFunctionals
/-! Actual two-parameter Maxwell logarithmic finite part, with
controlled UV remainder. No full finite-k implicit pole assertion. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticPhoton
open Complex Real MeasureTheory Filter Set
open BulkSound (S extn ext_val ext_cont)
open ShearVolterra (Seg)
open scoped Topology

def V(z:Par):S:=z.1•slope z+z.2•profile z
def remW(z:Par)(x:ℝ):ℂ:=(extn (slope z) x-z.1*A z 0)/(x:ℂ)
def remA(z:Par)(x:ℝ):ℂ:=(A z x-A z 0)/(x:ℂ)
def major(x:ℝ):ℝ:=8+6*|Real.log x|
theorem A0_source(z:Par):A z 0=source z:=A_profile z VectorShear.zero
theorem remA_actual(z:Par)(x:ℝ):remA z x=avg (slope z) x:=by
  have E:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) ((ext_cont (slope z)).intervalIntegrable 0 x)
    ((ext_cont (slope z)).intervalIntegrable x 1)
  unfold remA A avg
  rw [←E];ring

theorem actual_flux_tail(z:Par){x:ℝ}(xp:0<x)(x1:x≤1):
    flux z x=z.1+tail (V z) x:=by
  unfold flux tail
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have H:t∈Icc (0:ℝ) 1:=by
    rw [uIcc_of_le x1] at ht
    exact ⟨xp.le.trans ht.1,ht.2⟩
  let u:Seg:=⟨t,H⟩
  unfold g V
  change (z.1*extn (slope z) t+z.2*A z t)/(t:ℂ)=extn (z.1•slope z+z.2•profile z) t/(t:ℂ)
  rw [show t=(u:ℝ) by rfl,A_profile,ext_val]
  simp [extn,ShearVolterra.clip,projIcc_of_mem zero_le_one H] 

theorem remW_low {z:Par}(G:good z){x:ℝ}(hx:x∈Ioc 0 (1/2)):
    remW z x=(invh x:ℂ)*(z.1*avg (slope z) x-z.1-tail (V z) x+
      z.1*(x:ℂ)^3*A z 0):=by
  have x1:x≤1:=hx.2.trans (by norm_num)
  have D:=radial_identity G (⟨x,⟨hx.1.le,x1⟩⟩:Seg) hx.1
  change (h x:ℂ)*extn (slope z) x=z.1*A z x-(x:ℂ)*flux z x at D
  have hp:0<1-x^4:=by nlinarith [pow_le_pow_left₀ hx.1.le hx.2 4]
  rw [actual_flux_tail z hx.1 x1] at D
  have R:=remA_actual z x
  unfold remA at R
  unfold remW invh h at *
  push_cast at *
  have H:(1-(x:ℂ)^4)≠0:=by exact_mod_cast hp.ne'
  field_simp [ofReal_ne_zero.mpr hx.1.ne',H] at R ⊢
  linear_combination D+z.1*R



theorem A_bound(z:Par){x:ℝ}(hx:x∈Icc 0 1)(hs:‖slope z‖≤1):‖A z x‖≤2:=by
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=1)
    (f:=extn (slope z)) (C:=1) (fun u _=>((slope z).norm_coe_le_norm _).trans hs)
  unfold A
  apply (norm_sub_le ..).trans
  rw [norm_one]
  simp only [one_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)] at J
  linarith [hx.1]

theorem profile_bound(z:Par)(hs:‖slope z‖≤1):‖profile z‖≤2:=by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro u
  rw [←A_profile]
  exact A_bound z u.property hs

theorem V_bound(z:Par)(hl:‖z.1‖≤1)(hp:‖z.2‖≤1)(hs:‖slope z‖≤1):‖V z‖≤3:=by
  unfold V
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul]
  nlinarith [mul_le_mul hl hs (norm_nonneg _) (by norm_num:0≤(1:ℝ)),
    mul_le_mul hp (profile_bound z hs) (norm_nonneg _) (by norm_num:0≤(1:ℝ))]

theorem remW_bound {z:Par}(G:good z)(hl:‖z.1‖≤1)(hp:‖z.2‖≤1)(hs:‖slope z‖≤1)
    {x:ℝ}(hx:x∈Ioc 0 1):‖remW z x‖≤major x:=by
  have A0:=A_bound z (x:=0) (by constructor <;>norm_num) hs
  have W0:‖extn (slope z) x‖≤1:=((slope z).norm_coe_le_norm _).trans hs
  have L0:‖z.1*A z 0‖≤2:=by rw [norm_mul];nlinarith [mul_le_mul hl A0 (norm_nonneg _) (by norm_num:0≤(1:ℝ))]
  unfold major
  by_cases B:x≤1/2
  · have BV:=invh_bound (show x∈Ioc 0 (1/2) from ⟨hx.1,B⟩)
    have T:=tail_bound (V z) hx.1 hx.2
    have N:‖tail (V z) x‖≤3*|Real.log x|:=
      T.trans (mul_le_mul_of_nonneg_right (V_bound z hl hp hs) (abs_nonneg _))
    have G1:‖z.1*avg (slope z) x‖≤1:=by
      rw [norm_mul]
      nlinarith [mul_le_mul hl ((avg_bound (slope z) hx.1).trans hs) (norm_nonneg _) (by norm_num:0≤(1:ℝ))]
    have G2:‖z.1*(x:ℂ)^3*A z 0‖≤2:=by
      rw [show z.1*(x:ℂ)^3*A z 0=(z.1*A z 0)*(x:ℂ)^3 by ring,norm_mul,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2)).trans L0
    rw [remW_low G ⟨hx.1,B⟩,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg BV.1]
    have Q:‖z.1*avg (slope z) x-z.1-tail (V z) x+z.1*(x:ℂ)^3*A z 0‖≤
      4+3*|Real.log x|:=by
      exact (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans
        ((add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl).trans (by linarith)))
    nlinarith [mul_le_mul BV.2 Q (norm_nonneg _) (by norm_num:0≤(2:ℝ))]
  · rw [remW,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1,div_le_iff₀ hx.1]
    apply (norm_sub_le ..).trans
    have P:0≤|Real.log x|:=abs_nonneg _
    nlinarith [mul_nonneg P hx.1.le]

theorem major_int:IntervalIntegrable major volume 0 1:=by
  unfold major
  have J:IntervalIntegrable Real.log volume (0:ℝ) 1:=intervalIntegral.intervalIntegrable_log'
  exact intervalIntegrable_const.add (J.abs.const_mul 6)

theorem remW_meas(z:Par):Measurable (remW z):=
  ((ext_cont _).measurable.sub measurable_const).div continuous_ofReal.measurable

theorem remW_int {z:Par}(G:good z)(hl:‖z.1‖≤1)(hp:‖z.2‖≤1)(hs:‖slope z‖≤1):
    IntervalIntegrable (remW z) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact major_int.1.mono' (remW_meas z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx=>remW_bound G hl hp hs hx)

theorem remA_int(z:Par):IntervalIntegrable (remA z) volume 0 1:=by
  rw [show remA z=avg (slope z) from funext (remA_actual z),intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_const (C:=‖slope z‖) measure_Ioc_lt_top.ne).mono'
    (avg_meas _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx=>avg_bound _ hx.1)

#print axioms remW_low
#print axioms remW_bound
#print axioms remW_int
#print axioms remA_int
end AdS5CFT4.Gauge.MagneticPhoton
