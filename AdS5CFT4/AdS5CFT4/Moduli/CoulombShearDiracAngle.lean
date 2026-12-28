import AdS5CFT4.Moduli.CoulombShearDiracTrace
import AdS5CFT4.Moduli.CoulombShearScalarAngle
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShearDirac
open Real MeasureTheory
open scoped Interval

def angleIntensity(m k θ φ:ℝ):ℝ:=spinIntensity (sqrt (m^2+k^2)) m
 (k*sin θ*cos φ) (k*sin θ*sin φ) (k*cos θ)
theorem angle_intensity_exact(m k θ φ:ℝ):angleIntensity m k θ φ=
 2*(m^2+k^2)*k^2*sin θ^2-8*k^4*sin θ^4*cos φ^2*sin φ^2:=by
 have E:(sqrt (m^2+k^2))^2=m^2+k^2:=sq_sqrt (by positivity)
 have S:(k*sin θ*cos φ)^2+(k*sin θ*sin φ)^2=k^2*sin θ^2:=by
  calc
   _=k^2*sin θ^2*(cos φ^2+sin φ^2):=by ring
   _=_:=by rw [cos_sq_add_sin_sq,mul_one]
 have T:k^2*sin θ^2+(k*cos θ)^2=k^2:=by
  calc
   _=k^2*(sin θ^2+cos θ^2):=by ring
   _=_:=by rw [sin_sq_add_cos_sq,mul_one]
 unfold angleIntensity
 rw [actual_intensity _ _ _ _ _ (by rw [E];linarith [S,T]),E,S]
 ring
lemma polar_third:(∫θ in (0:ℝ)..π,sin θ^3)=4/3:=by
 change (∫θ in (0:ℝ)..π,sin θ^(1+2:ℕ))=4/3
 rw [integral_sin_pow]
 norm_num [integral_sin]
def diracMean(m k:ℝ):ℝ:=(∫θ:ℝ in 0..π,∫φ:ℝ in 0..(2*π),sin θ*angleIntensity m k θ φ)/(4*π)
lemma actual_inner_mean(m k θ:ℝ):
 (∫φ:ℝ in 0..(2*π),sin θ*angleIntensity m k θ φ)=
 4*π*(m^2+k^2)*k^2*sin θ^3-2*π*k^4*sin θ^5:=by
 simp_rw [angle_intensity_exact]
 have E(φ:ℝ):sin θ*(2*(m^2+k^2)*k^2*sin θ^2-8*k^4*sin θ^4*cos φ^2*sin φ^2)=
   2*(m^2+k^2)*k^2*sin θ^3-(8*k^4*sin θ^5)*(cos φ^2*sin φ^2):=by ring
 simp_rw [E]
 have A:Continuous (fun _:ℝ=>2*(m^2+k^2)*k^2*sin θ^3):=continuous_const
 have B:Continuous (fun φ:ℝ=>(8*k^4*sin θ^5)*(cos φ^2*sin φ^2)):=by fun_prop
 rw [intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),intervalIntegral.integral_const,intervalIntegral.integral_const_mul,CoulombShear.azimuth_fourth]
 simp only [sub_zero,smul_eq_mul]
 ring
theorem actual_dirac_mean(m k:ℝ):diracMean m k=4*k^2*(5*m^2+3*k^2)/15:=by
 unfold diracMean
 simp_rw [actual_inner_mean]
 have A:Continuous (fun θ:ℝ=>4*π*(m^2+k^2)*k^2*sin θ^3):=by fun_prop
 have B:Continuous (fun θ:ℝ=>2*π*k^4*sin θ^5):=by fun_prop
 rw [intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,polar_third,CoulombShear.polar_fifth]
 field_simp [pi_ne_zero] <;>ring
#print axioms actual_dirac_mean
end AdS5CFT4.Moduli.CoulombShearDirac
