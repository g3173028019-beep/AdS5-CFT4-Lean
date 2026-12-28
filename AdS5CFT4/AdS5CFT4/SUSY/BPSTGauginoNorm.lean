import AdS5CFT4.SUSY.BPSTGauginoGram
import AdS5CFT4.Protected.MaxwellSourceMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Actual Lebesgue-normalizable SS and SC selected modes on R⁴,
arbitrary positive instanton size r. The previous pointwise finite
color/spin Gram, not a fitted radial ansatz, supplies the two
profiles. Both integrability and exact values are checked using
the independent 4d scalar radial mass and real Haar dilation. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.SUSY.BPSTGaugino
open AdS5CFT4.Localization.BPSTConnection
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.MaxwellSource

def coord (x:E4):X:=fun i=>x i
lemma n2_coord (x:E4):n2 (coord x)=‖x‖^2:=by exact (EuclideanSpace.real_norm_sq_eq x).symm

theorem normSS_scale {r:ℝ}(hr:0<r)(x:E4)(j:Fin 2):
 colNorm SS r (coord x) j=(48/r^4)*scalar 4 (r⁻¹ • x):=by
 unfold scalar
 rw [colNormSS]
 unfold profile D
 rw [n2_coord,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
 have H:0<1+(r⁻¹*‖x‖)^2:=by positivity
 have G:0<‖x‖^2+r^2:=by positivity
 field_simp [hr.ne',H.ne',G.ne']
 ring

theorem normSC_scale {r:ℝ}(hr:0<r)(x:E4)(j:Fin 2):
 colNorm SC r (coord x) j=(48/r^2)*(scalar 3 (r⁻¹ • x)-scalar 4 (r⁻¹ • x)):=by
 unfold scalar
 rw [colNormSC]
 unfold profile D
 rw [n2_coord,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
 have H:0<1+(r⁻¹*‖x‖)^2:=by positivity
 have G:0<‖x‖^2+r^2:=by positivity
 field_simp [hr.ne',H.ne',G.ne']
 ring

theorem SS_normalizable {r:ℝ}(hr:0<r)(j:Fin 2):
 Integrable (fun x:E4=>colNorm SS r (coord x) j):=by
 simp_rw [normSS_scale hr]
 exact ((scalarL1 4 (by norm_num)).comp_smul (inv_ne_zero hr.ne')).const_mul _

theorem SC_normalizable {r:ℝ}(hr:0<r)(j:Fin 2):
 Integrable (fun x:E4=>colNorm SC r (coord x) j):=by
 simp_rw [normSC_scale hr]
 exact (((scalarL1 3 (by norm_num)).comp_smul (inv_ne_zero hr.ne')).sub
   ((scalarL1 4 (by norm_num)).comp_smul (inv_ne_zero hr.ne'))).const_mul _

private lemma dimE:Module.finrank ℝ E4=4:=by simp [E4,E]
theorem SS_integral {r:ℝ}(hr:0<r)(j:Fin 2):
 (∫x:E4,colNorm SS r (coord x) j)=8*π^2:=by
 simp_rw [normSS_scale hr]
 rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,dimE,
   radial_mass 4 (by norm_num)]
 simp only [smul_eq_mul,Nat.cast_ofNat]
 field_simp [hr.ne']
 ring

theorem SC_integral {r:ℝ}(hr:0<r)(j:Fin 2):
 (∫x:E4,colNorm SC r (coord x) j)=16*π^2*r^2:=by
 simp_rw [normSC_scale hr]
 rw [integral_const_mul,integral_sub ((scalarL1 3 (by norm_num)).comp_smul (inv_ne_zero hr.ne'))
  ((scalarL1 4 (by norm_num)).comp_smul (inv_ne_zero hr.ne'))]
 rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,
  Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,dimE,
   radial_mass 3 (by norm_num),radial_mass 4 (by norm_num)]
 simp only [smul_eq_mul,Nat.cast_ofNat]
 field_simp [hr.ne']
 ring
#print axioms SS_normalizable
#print axioms SC_normalizable
#print axioms SS_integral
#print axioms SC_integral
end AdS5CFT4.SUSY.BPSTGaugino
