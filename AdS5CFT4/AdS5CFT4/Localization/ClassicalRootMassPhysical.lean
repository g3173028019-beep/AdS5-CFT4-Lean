import AdS5CFT4.Localization.ClassicalRootMassModular
/-! # Physical B/C/D gauge coupling and normalized zero-sector dictionary
The convention is DGW arXiv:2202.05784 Eqs.(2.4),(2.6), App.B
(B.10),(B.12),(B.14), including the exceptional SO(3) coupling.
The Cartan eigenvalue rescalings are D/B g/(4π), C g/(4√2 π),
B1 √2g/(4π); the underlying unit variance Gaussian stays the same. -/
open MeasureTheory Filter Set Real Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassKernel MassModular MassLinear OrientifoldHermiteParity

def rawWeight {N:ℕ}(k:ℕ)(x:cartan N):ℝ:=
  if k=0 then rootD x^2 else if k=1 then rootB x^2 else rootC x^2
def rawFactor(N k:ℕ):ℝ:=if k=2 then 4^N else 1
theorem raw_eq {N:ℕ}(k:ℕ)(K:k≤2)(x:cartan N):
    rawWeight k x=rawFactor N k*parityWeyl (parity k) x:=by
  interval_cases k <;> simp [rawWeight,rawFactor,parity,rootD_sq,rootB_sq,rootC_sq]
theorem raw_measure {N:ℕ}(k:ℕ)(K:k≤2)(f:cartan N→ℝ):
    (∫x,rawWeight k x*f x ∂gaussianCartan N)/(∫x,rawWeight k x ∂gaussianCartan N)=
      (∫x,f x ∂μ N k)/P N k:=by
  unfold P rootPartition OrientifoldWilson.weightedPartition
  rw [measured_root]
  simp only [mul_one,raw_eq k K]
  have H(x:cartan N):rawFactor N k*parityWeyl (parity k) x*f x=
      rawFactor N k*(parityWeyl (parity k) x*f x):=by ring
  simp_rw [H,integral_const_mul]
  exact mul_div_mul_left _ _ (by unfold rawFactor;split_ifs <;> positivity)
def scale(N k:ℕ):ℝ:=
  if k=2 then 1/sqrt 2 else if k=1∧N=1 then sqrt 2 else 1
def dualCoxeter(N k:ℕ):ℝ:=
  if k=2 then (N:ℝ)+1 else if k=1∧N=1 then 2 else 2*(N:ℝ)-2+(k:ℝ)
theorem scale_pos(N k:ℕ):0<scale N k:=by unfold scale;split_ifs <;>positivity
theorem dual_normalization(N k:ℕ)(K:k≤2):
    hEff N k*(scale N k)^2=dualCoxeter N k:=by
  have S:sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  interval_cases k
  · norm_num [hEff,scale,dualCoxeter];ring
  · by_cases H:N=1
    · subst N;norm_num [hEff,scale,dualCoxeter,S]
    · simp [scale,dualCoxeter,H,hEff];ring
  · simp [scale,dualCoxeter,hEff,div_pow,S];ring
theorem color_D(N:ℕ):colorDim N (parity 0)=((2*(N:ℝ))*(2*N-1))/2:=by
  norm_num [colorDim,parity];ring
theorem color_B(N:ℕ):colorDim N (parity 1)=((2*(N:ℝ)+1)*(2*N))/2:=by
  norm_num [colorDim,parity];ring
theorem color_C(N:ℕ):colorDim N (parity 2)=((2*(N:ℝ))*(2*N+1))/2:=by
  norm_num [colorDim,parity];ring

def aGauge(N k:ℕ)(g:ℝ):ℝ:=dualCoxeter N k*g^2/(4*π^2)
def coupling(N k:ℕ)(g:ℝ):ℝ:=scale N k*g/(4*π)
theorem coupling_normalization (N k:ℕ)(K:k≤2)(g:ℝ):
    4*hEff N k*(coupling N k g)^2=aGauge N k g:=by
  unfold coupling aGauge
  rw [←dual_normalization N k K]
  field_simp [Real.pi_ne_zero]
theorem physical_weak (N k:ℕ)(K:k≤2)(h:0<hEff N k):
    Tendsto (fun g:ℝ↦G N k (coupling N k g)/aGauge N k g) (𝓝[≠] 0)
      (𝓝 ((3/2)*colorDim N (parity k)*moment 3)):=by
  have T:Tendsto (coupling N k) (𝓝[≠] 0) (𝓝[≠] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:Continuous (coupling N k):=by unfold coupling;fun_prop
      have H:coupling N k 0=0:=by simp [coupling]
      simpa only [H] using (C.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with g hg
      change g≠0 at hg
      exact div_ne_zero (mul_ne_zero (scale_pos N k).ne' hg) (by positivity)
  simpa only [Function.comp_def,coupling_normalization N k K] using (weak N k K h).comp T
theorem physical_operator (N k:ℕ)(K:k≤2){y:ℝ}(hy:0<y):
    y^2/4*deriv (deriv (fun u↦deriv (deriv (fun m↦log (Z N k (scale N k*rho u) m))) 0)) y=
      G N k (scale N k*rho y):=operator N k K (scale N k) hy
#print axioms raw_measure
#print axioms physical_weak
#print axioms physical_operator
end AdS5CFT4.Localization.ClassicalRootMass
