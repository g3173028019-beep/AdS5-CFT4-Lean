import AdS5CFT4.Moduli.CoulombShearDiracThreshold
import AdS5CFT4.Moduli.CoulombThresholdMomentTower
import AdS5CFT4.Moduli.CoulombShearInverseMoment
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShearDirac
open Real MeasureTheory CoulombThreshold

def diracInverse (m s:ℝ):ℝ:=diracThreshold m s/s^5
lemma actual_dirac_inverse_mix(m s:ℝ):
 diracInverse m s=(1/60)*(3*towerSpectral m 0 s-(4*m^2)*towerSpectral m 1 s-2*(4*m^2)^2*towerSpectral m 2 s):=by
 unfold diracInverse
 by_cases H:4*m^2<s
 · rw [actual_dirac_above H]
   simp [towerSpectral,threshold,H]
   have sp:0<s:=(show 0≤4*m^2 by positivity).trans_lt H
   field_simp [sp.ne',pi_ne_zero] <;>ring
 · rw [dirac_below (le_of_not_gt H)]
   simp [towerSpectral,threshold,H]
theorem actual_dirac_inverse_moment{m:ℝ}(mp:0<m):
 Integrable (diracInverse m) ∧ (∫s:ℝ,diracInverse m s)=1/(34560*π^2*m^4):=by
 obtain ⟨I0,E0⟩:=actual_spectral_moment_tower mp 0
 obtain ⟨I1,E1⟩:=actual_spectral_moment_tower mp 1
 obtain ⟨I2,E2⟩:=actual_spectral_moment_tower mp 2
 have X:=I0.const_mul (3:ℝ)
 have Y:=I1.const_mul (4*m^2)
 have Z:=I2.const_mul (2*(4*m^2)^2)
 have F:diracInverse m=fun s:ℝ=>(1/60)*(3*towerSpectral m 0 s-(4*m^2)*towerSpectral m 1 s-2*(4*m^2)^2*towerSpectral m 2 s):=funext (actual_dirac_inverse_mix m)
 rw [F]
 refine ⟨((X.sub Y).sub Z).const_mul _,?_⟩
 rw [integral_const_mul]
 change (1/60)*(∫a:ℝ, ((fun x=>3*towerSpectral m 0 x)-(fun x=>4*m^2*towerSpectral m 1 x)-(fun x=>2*(4*m^2)^2*towerSpectral m 2 x)) a)=_
 rw [integral_sub (X.sub Y) Z,integral_sub X Y,
  integral_const_mul,integral_const_mul,integral_const_mul,E0,E1,E2]
 norm_num [towerCoeff]
 field_simp [pi_ne_zero,mp.ne'] <;>ring
theorem dirac_scalar_inverse_ratio{m:ℝ}(mp:0<m):
 (∫s:ℝ,diracInverse m s)=7*(∫s:ℝ,CoulombShear.shearInverse m s):=by
 rw [(actual_dirac_inverse_moment mp).2,(CoulombShear.actual_shear_inverse_moment mp).2]
 unfold CoulombShear.shearFourth
 ring
#print axioms actual_dirac_inverse_moment
#print axioms dirac_scalar_inverse_ratio
end AdS5CFT4.Moduli.CoulombShearDirac
