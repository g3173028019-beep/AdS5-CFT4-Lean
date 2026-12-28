import AdS5CFT4.Moduli.CoulombShearProcaTrace
import AdS5CFT4.Moduli.CoulombShearDiracThreshold
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShearProca
open Real MeasureTheory Set Filter
open scoped Interval Topology
open StaticForce (radialWeight density totalEnergy)
open CoulombThreshold (threshold momentum_sq velocity_threshold)
def angleIntensity(m k θ φ:ℝ):ℝ:=physicalIntensity (sqrt (m^2+k^2)) m
 (k*sin θ*cos φ) (k*sin θ*sin φ) (k*cos θ)
theorem angle_exact {m:ℝ}(mp:0<m)(k θ φ:ℝ):angleIntensity m k θ φ=
 8*(m^2+k^2)^2-8*(m^2+k^2)*k^2*sin θ^2+12*k^4*sin θ^4*cos φ^2*sin φ^2:=by
 have Q:0<m^2+k^2:=by positivity
 have E:(sqrt (m^2+k^2))^2=m^2+k^2:=sq_sqrt Q.le
 have S:(k*sin θ*cos φ)^2+(k*sin θ*sin φ)^2=k^2*sin θ^2:=by
   calc
    _=k^2*sin θ^2*(cos φ^2+sin φ^2):=by ring
    _=_:=by rw [cos_sq_add_sin_sq,mul_one]
 have T:k^2*sin θ^2+(k*cos θ)^2=k^2:=by
   calc
    _=k^2*(sin θ^2+cos θ^2):=by ring
    _=_:=by rw [sin_sq_add_cos_sq,mul_one]
 unfold angleIntensity
 rw [actual_physical_intensity (sqrt_pos.mpr Q) mp (by rw [E];linarith [S,T])]
 have E4:(sqrt (m^2+k^2))^4=(m^2+k^2)^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,E]
 rw [E4,E,S];ring
def meanPoly(m k:ℝ):ℝ:=8*(m^2+k^2)^2-16*(m^2+k^2)*k^2/3+4*k^4/5
def procaMean(m k:ℝ):ℝ:=(∫θ:ℝ in 0..π,∫φ:ℝ in 0..(2*π),sin θ*angleIntensity m k θ φ)/(4*π)
lemma inner_mean {m:ℝ}(mp:0<m)(k θ:ℝ):
 (∫φ:ℝ in 0..(2*π),sin θ*angleIntensity m k θ φ)=
 16*π*(m^2+k^2)^2*sin θ-16*π*(m^2+k^2)*k^2*sin θ^3+3*π*k^4*sin θ^5:=by
 simp_rw [angle_exact mp]
 have R(φ:ℝ):sin θ*(8*(m^2+k^2)^2-8*(m^2+k^2)*k^2*sin θ^2+12*k^4*sin θ^4*cos φ^2*sin φ^2)=
   (8*(m^2+k^2)^2*sin θ-8*(m^2+k^2)*k^2*sin θ^3)+(12*k^4*sin θ^5)*(cos φ^2*sin φ^2):=by ring
 simp_rw [R]
 have A:Continuous (fun _:ℝ=>8*(m^2+k^2)^2*sin θ-8*(m^2+k^2)*k^2*sin θ^3):=continuous_const
 have B:Continuous (fun φ:ℝ=>(12*k^4*sin θ^5)*(cos φ^2*sin φ^2)):=by fun_prop
 rw [intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),intervalIntegral.integral_const,intervalIntegral.integral_const_mul,CoulombShear.azimuth_fourth]
 simp only [sub_zero,smul_eq_mul];ring
theorem actual_proca_mean {m:ℝ}(mp:0<m)(k:ℝ):procaMean m k=meanPoly m k:=by
 unfold procaMean meanPoly
 simp_rw [inner_mean mp]
 have A:Continuous (fun θ:ℝ=>16*π*(m^2+k^2)^2*sin θ):=by fun_prop
 have B:Continuous (fun θ:ℝ=>16*π*(m^2+k^2)*k^2*sin θ^3):=by fun_prop
 have C:Continuous (fun θ:ℝ=>3*π*k^4*sin θ^5):=by fun_prop
 have AB:Continuous (fun θ:ℝ=>16*π*(m^2+k^2)^2*sin θ-16*π*(m^2+k^2)*k^2*sin θ^3):=A.sub B
 rw [intervalIntegral.integral_add (AB.intervalIntegrable _ _) (C.intervalIntegrable _ _),
 intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
 intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
 integral_sin,CoulombShearDirac.polar_third,CoulombShear.polar_fifth]
 simp [cos_pi,cos_zero] <;> field_simp [pi_ne_zero] <;>ring
def procaBin(m p:ℝ):ℝ:=1/π*∫k in (0:ℝ)..p,radialWeight m m k*procaMean m k
def procaDensity(m p:ℝ):ℝ:=deriv (procaBin m) p/deriv (totalEnergy m m) p
theorem actual_proca_jet {m:ℝ}(mp:0<m)(p:ℝ):
 HasDerivAt (procaBin m) (1/π*(radialWeight m m p*meanPoly m p)) p:=by
 unfold procaBin
 simp_rw [actual_proca_mean mp]
 have C:Continuous (fun k:ℝ=>radialWeight m m k*meanPoly m k):=
   (StaticForce.radial_continuous mp mp).mul (by unfold meanPoly;fun_prop)
 exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
 C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_mul (1/π)
theorem actual_proca_density {m p:ℝ}(mp:0<m):procaDensity m p=density m m p*meanPoly m p:=by
 rw [procaDensity,(actual_proca_jet mp p).deriv,density,(StaticForce.phaseBin_jet mp mp p).deriv]
 ring
def procaThreshold(m s:ℝ):ℝ:=threshold m s*meanPoly m (CoulombThreshold.momentum m s)
theorem actual_proca_measure {m s:ℝ}(mp:0<m)(above:4*m^2<s):
 procaDensity m (CoulombThreshold.momentum m s)/(2*π)=procaThreshold m s:=by
 rw [actual_proca_density mp,procaThreshold,←CoulombThreshold.actual_measured_threshold mp above]
 ring
theorem proca_above {m s:ℝ}(above:4*m^2<s):
 procaThreshold m s=(13*s^2+56*m^2*s+48*m^4)*sqrt (1-4*m^2/s)/(960*π^2):=by
 unfold procaThreshold meanPoly
 rw [threshold,if_pos above,show (CoulombThreshold.momentum m s)^4=((CoulombThreshold.momentum m s)^2)^2 by ring,momentum_sq above]
 ring
/-- One full charge-one complex W multiplet: five complex orthogonal
scalars, four Dirac, one complex massive Proca from physical 8+8.
Original Gaussian phase space and earlier actual other channels. -/
def multiplet(m s:ℝ):ℝ:=5*CoulombShear.stressThreshold m s+4*CoulombShearDirac.diracThreshold m s+procaThreshold m s
lemma multiplet_polynomial(m k:ℝ):
 5*(4*k^4/15)+4*(4*k^2*(5*m^2+3*k^2)/15)+meanPoly m k=8*(m^2+k^2)^2:=by
 unfold meanPoly;ring
theorem exact_full_above {m s:ℝ}(above:4*m^2<s):
 multiplet m s=s^2*sqrt (1-4*m^2/s)/(32*π^2):=by
 unfold multiplet CoulombShear.stressThreshold CoulombShearDirac.diracThreshold procaThreshold
 rw [show 5*(threshold m s*(4*(CoulombThreshold.momentum m s)^4/15))+4*(threshold m s*(4*(CoulombThreshold.momentum m s)^2*(5*m^2+3*(CoulombThreshold.momentum m s)^2)/15))+threshold m s*meanPoly m (CoulombThreshold.momentum m s)=
     threshold m s*(5*(4*(CoulombThreshold.momentum m s)^4/15)+4*(4*(CoulombThreshold.momentum m s)^2*(5*m^2+3*(CoulombThreshold.momentum m s)^2)/15)+meanPoly m (CoulombThreshold.momentum m s)) by ring,
     multiplet_polynomial,threshold,if_pos above,momentum_sq above]
 ring
theorem exact_full_below {m s:ℝ}(below:s≤4*m^2):multiplet m s=0:=by
 simp [multiplet,procaThreshold,CoulombShear.stressThreshold,CoulombShearDirac.diracThreshold,threshold,not_lt.mpr below]
theorem exact_full_measure {m s:ℝ}(mp:0<m)(above:4*m^2<s):
 5*(CoulombShear.weightedDensity m (CoulombThreshold.momentum m s)/(2*π))+
 4*(CoulombShearDirac.diracDensity m (CoulombThreshold.momentum m s)/(2*π))+
 procaDensity m (CoulombThreshold.momentum m s)/(2*π)=s^2*sqrt (1-4*m^2/s)/(32*π^2):=by
 rw [CoulombShear.actual_stress_measure mp above,CoulombShearDirac.actual_dirac_measure mp above,actual_proca_measure mp above]
 exact exact_full_above above
#print axioms actual_proca_mean
#print axioms actual_proca_measure
#print axioms proca_above
#print axioms exact_full_measure
#print axioms exact_full_below
end AdS5CFT4.Moduli.CoulombShearProca
