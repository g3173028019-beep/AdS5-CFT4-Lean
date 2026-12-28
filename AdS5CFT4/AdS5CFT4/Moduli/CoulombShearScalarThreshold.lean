import AdS5CFT4.Moduli.CoulombShearScalarAngle
/-! Original weighted rest-frame invariant pair bin with an actual
Txy scalar insertion. Its energy derivative and phase conversion
give the shear spectral threshold, not a guessed power law. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open Real MeasureTheory Set Filter
open scoped Interval Topology
open StaticForce (radialWeight density energy totalEnergy)
open CoulombThreshold (threshold momentum momentum_pos momentum_sq velocity_threshold)

def weightedBin(m p:ℝ):ℝ:=
 1/π*∫k in (0:ℝ)..p,radialWeight m m k * intensityMean m k
def weightedDensity(m p:ℝ):ℝ:=deriv (weightedBin m) p/deriv (totalEnergy m m) p

theorem actual_weighted_jet {m:ℝ}(mp:0<m)(p:ℝ):
 HasDerivAt (weightedBin m) (1/π*(radialWeight m m p*(4*p^4/15))) p:=by
 have E(k:ℝ):radialWeight m m k*intensityMean m k=radialWeight m m k*(4*k^4/15):=by rw [actual_intensity_mean]
 unfold weightedBin
 simp_rw [E]
 have C:Continuous (fun k=>radialWeight m m k*(4*k^4/15)):=
   (StaticForce.radial_continuous mp mp).mul (by fun_prop)
 exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
  C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_mul (1/π)

theorem actual_weighted_density {m p:ℝ}(mp:0<m):
 weightedDensity m p=density m m p*(4*p^4/15):=by
 rw [weightedDensity,(actual_weighted_jet mp p).deriv,density,(StaticForce.phaseBin_jet mp mp p).deriv]
 ring

def stressThreshold(m s:ℝ):ℝ:=threshold m s*(4*(momentum m s)^4/15)

theorem actual_stress_measure {m s:ℝ}(mp:0<m)(above:4*m^2<s):
 weightedDensity m (momentum m s)/(2*π)=stressThreshold m s:=by
 rw [actual_weighted_density mp,stressThreshold,←CoulombThreshold.actual_measured_threshold mp above]
 ring

theorem actual_stress_above {m s:ℝ}(above:4*m^2<s):
 stressThreshold m s=s^2/(960*π^2)*(sqrt (1-4*m^2/s))^5:=by
 have P:0<s:=by nlinarith [sq_nonneg m]
 have Q:0≤1-4*m^2/s:=by rw [sub_nonneg,div_le_one P];exact above.le
 rw [stressThreshold,threshold,if_pos above,pow_mul (momentum m s) 2 2,momentum_sq above]
 have T:(sqrt (1-4*m^2/s))^2=1-4*m^2/s:=sq_sqrt Q
 rw [show (5:ℕ)=2+2+1 by decide,pow_add,pow_add,T]
 ring_nf
 field_simp [P.ne',pi_ne_zero]
 <;>ring

theorem stress_below {m s:ℝ}(below:s≤4*m^2):stressThreshold m s=0:=by
 simp [stressThreshold,threshold,not_lt.mpr below]

theorem exact_shear_cusp {m:ℝ}(mp:0<m):
 Tendsto (fun h=>stressThreshold m (4*m^2+h)/(h^2*sqrt h)) (𝓝[>]0)
   (𝓝 (1/(1920*π^2*m))) :=by
 have F:ContinuousAt (fun h:ℝ=>1/(960*π^2*sqrt (4*m^2+h))) 0:=by
  have H:Continuous (fun h:ℝ=>960*π^2*sqrt (4*m^2+h)):=
   ((continuous_const.add continuous_id).sqrt).const_mul _
  have Z:960*π^2*sqrt (4*m^2+0)≠0:=by positivity
  exact (continuousAt_const (y:=(1:ℝ))).div H.continuousAt Z
 have J:=F.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
 have S:sqrt (4*m^2)=2*m:=by rw [show 4*m^2=(2*m)^2 by ring,sqrt_sq (by positivity)]
 simp only [add_zero,S] at J
 have E:(1:ℝ)/(960*π^2*(2*m))=1/(1920*π^2*m):=by ring
 rw [E] at J
 apply J.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 have hp:0<h:=hh
 have sp:0<4*m^2+h:=by positivity
 rw [actual_stress_above (by linarith)]
 have Q:1-4*m^2/(4*m^2+h)=h/(4*m^2+h):=by field_simp [sp.ne'];ring
 rw [Q,sqrt_div hp.le]
 have A:(sqrt h)^4=h^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hp.le]
 have B:(sqrt (4*m^2+h))^4=(4*m^2+h)^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt sp.le]
 field_simp [(sqrt_pos.mpr hp).ne',(sqrt_pos.mpr sp).ne',pi_ne_zero,hp.ne',sp.ne']
 rw [A,B]
 ring

#print axioms actual_weighted_jet
#print axioms actual_stress_measure
#print axioms actual_stress_above
#print axioms exact_shear_cusp
end AdS5CFT4.Moduli.CoulombShear
