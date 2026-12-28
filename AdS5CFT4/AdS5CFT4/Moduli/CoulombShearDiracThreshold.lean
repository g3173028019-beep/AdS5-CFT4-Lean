import AdS5CFT4.Moduli.CoulombShearDiracAngle
import AdS5CFT4.Moduli.CoulombShearScalarThreshold
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShearDirac
open Real MeasureTheory Set Filter
open scoped Interval Topology
open StaticForce (radialWeight density energy totalEnergy)
open CoulombThreshold (threshold momentum momentum_pos momentum_sq velocity_threshold)

def diracBin(m p:ℝ):ℝ:=1/π*∫k in (0:ℝ)..p,radialWeight m m k * diracMean m k
def diracDensity(m p:ℝ):ℝ:=deriv (diracBin m) p/deriv (totalEnergy m m) p
theorem actual_dirac_jet{m:ℝ}(mp:0<m)(p:ℝ):
 HasDerivAt (diracBin m) (1/π*(radialWeight m m p*(4*p^2*(5*m^2+3*p^2)/15))) p:=by
 unfold diracBin
 simp_rw [actual_dirac_mean]
 have C:Continuous (fun k:ℝ=>radialWeight m m k*(4*k^2*(5*m^2+3*k^2)/15)):=
   (StaticForce.radial_continuous mp mp).mul (by fun_prop)
 exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
  C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_mul (1/π)
theorem actual_dirac_density{m p:ℝ}(mp:0<m):
 diracDensity m p=density m m p*(4*p^2*(5*m^2+3*p^2)/15):=by
 rw [diracDensity,(actual_dirac_jet mp p).deriv,density,(StaticForce.phaseBin_jet mp mp p).deriv]
 ring
def diracThreshold(m s:ℝ):ℝ:=threshold m s*(4*(momentum m s)^2*(5*m^2+3*(momentum m s)^2)/15)
theorem actual_dirac_measure{m s:ℝ}(mp:0<m)(above:4*m^2<s):
 diracDensity m (momentum m s)/(2*π)=diracThreshold m s:=by
 rw [actual_dirac_density mp,diracThreshold,←CoulombThreshold.actual_measured_threshold mp above]
 ring
theorem actual_dirac_above{m s:ℝ}(above:4*m^2<s):
 diracThreshold m s=(s-4*m^2)*(3*s+8*m^2)*sqrt (1-4*m^2/s)/(960*π^2):=by
 rw [diracThreshold,threshold,if_pos above,momentum_sq above]
 ring
theorem dirac_below{m s:ℝ}(below:s≤4*m^2):diracThreshold m s=0:=by
 simp [diracThreshold,threshold,not_lt.mpr below]
theorem exact_dirac_cusp{m:ℝ}(mp:0<m):
 Tendsto (fun h=>diracThreshold m (4*m^2+h)/(h*sqrt h)) (𝓝[>]0) (𝓝 (m/(96*π^2))) :=by
 have F:ContinuousAt (fun h:ℝ=>(3*(4*m^2+h)+8*m^2)/(960*π^2*sqrt (4*m^2+h))) 0:=by
  have A:Continuous (fun h:ℝ=>3*(4*m^2+h)+8*m^2):=by fun_prop
  have B:Continuous (fun h:ℝ=>960*π^2*sqrt (4*m^2+h)):=by fun_prop
  exact A.continuousAt.div B.continuousAt (by positivity)
 have J:=F.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
 have S:sqrt (4*m^2)=2*m:=by rw [show 4*m^2=(2*m)^2 by ring,sqrt_sq (by positivity)]
 simp only [add_zero,S] at J
 have E:(3*(4*m^2)+8*m^2)/(960*π^2*(2*m))=m/(96*π^2):=by field_simp [mp.ne',pi_ne_zero] <;>ring
 rw [E] at J
 apply J.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 have hp:0<h:=hh
 have sp:0<4*m^2+h:=by positivity
 rw [actual_dirac_above (by linarith)]
 have Q:1-4*m^2/(4*m^2+h)=h/(4*m^2+h):=by field_simp [sp.ne'];ring
 rw [Q,sqrt_div hp.le]
 field_simp [(sqrt_pos.mpr hp).ne',(sqrt_pos.mpr sp).ne',pi_ne_zero,hp.ne'] <;>ring
theorem massless_spin_ratio{s:ℝ}(sp:0<s):diracThreshold 0 s=3*CoulombShear.stressThreshold 0 s:=by
 rw [actual_dirac_above (m:=0) (by simpa using sp),CoulombShear.actual_stress_above (m:=0) (by simpa using sp)]
 simp <;>ring
#print axioms actual_dirac_measure
#print axioms exact_dirac_cusp
#print axioms massless_spin_ratio
end AdS5CFT4.Moduli.CoulombShearDirac
