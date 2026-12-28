import AdS5CFT4.Moduli.BFMixedBoundary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Physical Lorentzian Poincaré AdS₅ scalar instabilities with mixed BF
boundary conditions. The radial equation is extracted from the original
metric, inverse, determinant and actual scalar currents. The radial
normalization is the KG time-slice weight √h/N, not the bulk Euclidean
action volume. Translationally homogeneous perturbations are understood
per unit boundary spatial volume (or on a finite periodic box). -/
noncomputable section
namespace AdS5CFT4.Moduli.BFMixed
open Real Matrix MeasureTheory Set Finset Filter
open scoped BigOperators Topology

def eta5(i:Fin 5):ℝ:=if i=0 then -1 else 1
def poincMetric(L z:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal (fun i=>eta5 i*(L/z)^2)
def poincInverse(L z:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal (fun i=>eta5 i*(z/L)^2)
def poincDensity(L z:ℝ):ℝ:=sqrt (-(poincMetric L z).det)

theorem poinc_inverse {L z:ℝ}(lp:0<L)(zp:0<z):poincMetric L z*poincInverse L z=1:=by
  rw [poincMetric,poincInverse,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    simp [eta5,Matrix.one_apply]
    split_ifs <;>field_simp [lp.ne',zp.ne']
  · simp [Matrix.one_apply,h]

theorem poinc_density {L z:ℝ}(lp:0<L)(zp:0<z):poincDensity L z=(L/z)^5:=by
  rw [poincDensity,poincMetric,Matrix.det_diagonal]
  have e:(∏i:Fin 5,eta5 i*(L/z)^2)= -((L/z)^5)^2:=by
    simp [Fin.prod_univ_succ,eta5]
    ring
  rw [e,neg_neg,sqrt_sq (by positivity)]

def spatialGram(L z:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=fun i j=>poincMetric L z i.succ j.succ
def kgWeight(L z:ℝ):ℝ:=sqrt (spatialGram L z).det/sqrt (-poincMetric L z 0 0)

theorem actual_KG_weight {L z:ℝ}(lp:0<L)(zp:0<z):kgWeight L z=L^3/z^3:=by
  have e:spatialGram L z=(L/z)^2•(1:Matrix (Fin 4) (Fin 4) ℝ):=by
    ext i j
    by_cases h:i=j <;>simp [spatialGram,poincMetric,eta5,h,Matrix.one_apply]
  rw [kgWeight,e,Matrix.det_smul,Matrix.det_one,Fintype.card_fin]
  have h:sqrt (((L/z)^2)^4*1)=(L/z)^4:=by
    rw [show ((L/z)^2)^4*1=((L/z)^4)^2 by ring,sqrt_sq (by positivity)]
  rw [h]
  simp [poincMetric,eta5,sqrt_sq (show 0≤L/z by positivity)]
  field_simp [lp.ne',zp.ne']
  <;>ring

def timeWave(p t z:ℝ):ℝ:=exp (p*t)*BFmode p z
/-- The homogeneous scalar has only time and radial current. These
are read from the actual full diagonal inverse metric, not assigned
independent effective weights. -/
def timeCurrent(L p t z:ℝ):ℝ:=poincDensity L z*poincInverse L z 0 0*deriv (fun t=>timeWave p t z) t
def radialCurrent(L p t z:ℝ):ℝ:=poincDensity L z*poincInverse L z 4 4*deriv (timeWave p t) z

theorem time_current_exact {L p z:ℝ}(lp:0<L)(zp:0<z)(t:ℝ):
    timeCurrent L p t z= -(L^3/z^3)*p*exp (p*t)*BFmode p z:=by
  unfold timeCurrent timeWave
  have h:=(((hasDerivAt_id t).const_mul p).exp).mul_const (BFmode p z)
  simp only [id_eq,mul_one] at h
  rw [h.deriv,poinc_density lp zp]
  simp [poincInverse,eta5]
  field_simp [lp.ne',zp.ne']
  <;>ring

theorem radial_current_exact {L p z:ℝ}(lp:0<L)(pp:0<p)(zp:0<z)(t:ℝ):
    radialCurrent L p t z=(L^3/z^3)*exp (p*t)*deriv (BFmode p) z:=by
  unfold radialCurrent timeWave
  have h:HasDerivAt (fun z=>exp (p*t)*BFmode p z) (exp (p*t)*deriv (BFmode p) z) z:=by
    apply ((radial_mode_first pp zp).const_mul (exp (p*t))).congr_deriv
    rw [(radial_mode_first pp zp).deriv]
  rw [h.deriv,poinc_density lp zp]
  simp [poincInverse,eta5]
  field_simp [lp.ne',zp.ne']
  <;>ring

def actualKG(L p t z:ℝ):ℝ:=(deriv (fun t=>timeCurrent L p t z) t+deriv (radialCurrent L p t) z)/poincDensity L z+4/L^2*timeWave p t z

theorem actual_Lorentzian_KG {L p z:ℝ}(lp:0<L)(pp:0<p)(zp:0<z)(t:ℝ):actualKG L p t z=0:=by
  have et:(fun t=>timeCurrent L p t z)=fun t=> -(L^3/z^3)*p*exp (p*t)*BFmode p z:=funext (time_current_exact lp zp)
  have dt:=((((hasDerivAt_id t).const_mul p).exp).const_mul (-(L^3/z^3)*p)).mul_const (BFmode p z)
  have rz:radialCurrent L p t=ᶠ[𝓝 z](fun z=>(L^3/z^3)*exp (p*t)*deriv (BFmode p) z):=by
    filter_upwards [eventually_gt_nhds zp] with u hu
    exact radial_current_exact lp pp hu t
  have rj:HasDerivAt (fun z:ℝ=>L^3/z^3) (-3*L^3/z^4) z:=by
    apply ((hasDerivAt_const z (L^3)).div (hasDerivAt_pow 3 z) (pow_ne_zero 3 zp.ne')).congr_deriv
    field_simp [zp.ne'];ring
  have dj:=((rj.mul_const (exp (p*t))).mul (radial_mode_second pp zp)).congr_of_eventuallyEq rz
  have hder:HasDerivAt (radialCurrent L p t)
      (-3*L^3/z^4*exp (p*t)*deriv (BFmode p) z+(L^3/z^3)*exp (p*t)*deriv (deriv (BFmode p)) z) z:=by
    apply dj.congr_deriv
    rw [(radial_mode_second pp zp).deriv]
  unfold actualKG timeWave
  simp only [id_eq,mul_one] at dt
  rw [et,dt.deriv,hder.deriv,poinc_density lp zp]
  calc
    _=exp (p*t)/L^2*(z^2*deriv (deriv (BFmode p)) z-3*z*deriv (BFmode p) z+4*BFmode p z-p^2*z^2*BFmode p z):=by
      field_simp [lp.ne',zp.ne'];ring
    _=0:=by rw [true_BF_radial_ODE pp zp,mul_zero]

/-- The exact radial KG weight from the genuine hypersurface metric
multiplies the now independently measured K₀ norm. -/
theorem actual_radial_KG_norm {L p:ℝ}(lp:0<L)(pp:0<p):
    IntegrableOn (fun z=>kgWeight L z*BFmode p z^2) (Ioi (0:ℝ))∧
    (∫z in Ioi (0:ℝ),kgWeight L z*BFmode p z^2)=L^3/(2*p^2):=by
  have e(z:ℝ)(hz:0<z):kgWeight L z*BFmode p z^2=L^3*(z*K0 (p*z)^2):=by
    rw [actual_KG_weight lp hz,BFmode]
    field_simp [hz.ne']
    <;>ring
  constructor
  · apply IntegrableOn.congr_fun ((exact_scaled_K0_norm pp).1.const_mul (L^3)) _ measurableSet_Ioi
    intro z hz
    exact (e z (mem_Ioi.mp hz)).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>e z (mem_Ioi.mp hz)),integral_const_mul,(exact_scaled_K0_norm pp).2]
    ring
#print axioms actual_KG_weight
#print axioms actual_Lorentzian_KG
#print axioms actual_radial_KG_norm
end AdS5CFT4.Moduli.BFMixed
