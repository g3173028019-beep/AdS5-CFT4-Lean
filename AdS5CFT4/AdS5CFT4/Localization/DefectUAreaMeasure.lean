import AdS5CFT4.Localization.DefectLaguerreAddition
import AdS5CFT4.Localization.DefectTopGram
import Mathlib.Probability.Moments.MGFAnalytic
/-! Every finite U(N) analytically continued circular area source
has a genuine positive scalar measure. Use the actual Hermite
orbital weights and a finite Laguerre addition identity. The
physical localization of the area source is the existing input;
no identification of every finite-color multitrace operator.
SU(N) Gaussian center deconvolution is not inferred. -/
noncomputable section
open Real Polynomial Finset MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace AdS5CFT4.Localization.DefectUArea
open AdS5CFT4.Localization DefectLaguerreAddition

def amp(n m:ℕ)(z:ℝ):ℝ:=L (n-m) z/(associatedAtNeg (n+1) z*(m.factorial:ℝ))
def weightPoly(n:ℕ)(z:ℝ):ℝ[X]:=∑m∈range (n+1),C (amp n m z)*(hermiteR m)^2
def w(n:ℕ)(z x:ℝ):ℝ:=(weightPoly n z).eval x
def law(n:ℕ)(z:ℝ):Measure ℝ:=stdGaussian.withDensity (fun x↦ENNReal.ofReal (w n z x))
def ins(z x:ℝ):ℝ:=sqrt z*x
def areaSource(n:ℕ)(z t:ℝ):ℝ:=sourceLoop (n+1) (z*(1+t^2))/sourceLoop (n+1) z

theorem L_pos(n:ℕ){z:ℝ}(Z:0≤z):0<L n z:=by
  rw [L,laguerre_negative]
  apply sum_pos' (fun k _↦by positivity)
  refine ⟨0,mem_range.mpr (by omega),?_⟩;simp
theorem amp_pos(n m:ℕ){z:ℝ}(Z:0≤z):0<amp n m z:=by
  unfold amp
  positivity [L_pos (n-m) Z,assoc_positive (show 0<n+1 by omega) Z]
theorem w_eq(n:ℕ)(z x:ℝ):w n z x=∑m∈range (n+1),amp n m z*((hermiteR m).eval x)^2:=by
  unfold w weightPoly
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow]
theorem w_pos(n:ℕ){z:ℝ}(Z:0≤z)(x:ℝ):0<w n z x:=by
  rw [w_eq]
  apply sum_pos' (fun m _↦mul_nonneg (amp_pos n m Z).le (sq_nonneg _))
  refine ⟨0,mem_range.mpr (by omega),?_⟩
  simpa using amp_pos n 0 Z

def tiltLin(t:ℝ):ℝ[X] →ₗ[ℝ] ℝ where
  toFun:=fun p↦gaussianPoly p t
  map_add':=fun p q↦gaussianPoly_add p q t
  map_smul':=fun c p↦by simp only [Polynomial.smul_eq_C_mul,gaussianPoly_C_mul,smul_eq_mul,RingHom.id_apply]
theorem tilt_sum(n:ℕ)(z t:ℝ):
    gaussianPoly (weightPoly n z) t=∑m∈range (n+1),amp n m z*hermiteGram m m t:=by
  change tiltLin t (weightPoly n z)=_
  rw [weightPoly,map_sum]
  apply sum_congr rfl;intro m _
  change gaussianPoly (C (amp n m z)*(hermiteR m)^2) t=_
  rw [gaussianPoly_C_mul,pow_two,←hermiteGram]
theorem tilted_weight_L1(n:ℕ)(z t:ℝ):
    Integrable (fun x↦exp (t*ins z x)*w n z x) stdGaussian:=by
  apply (integrable_gaussianPoly (weightPoly n z) (t*sqrt z)).congr
  filter_upwards with x
  unfold ins w
  rw [show t*(sqrt z*x)=t*sqrt z*x by ring,mul_comm]
theorem law_all_exp(n:ℕ){z:ℝ}(Z:0≤z)(t:ℝ):
    Integrable (fun x↦exp (t*ins z x)) (law n z):=by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul₀' (f:=fun x:ℝ↦ENNReal.ofReal (w n z x))
    ((ENNReal.measurable_ofReal.comp (show Continuous (w n z) by unfold w;fun_prop).measurable).aemeasurable) (by simp)]
  apply (tilted_weight_L1 n z t).congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (w_pos n Z x).le,smul_eq_mul,mul_comm]
theorem all_exp_domain(n:ℕ){z:ℝ}(Z:0≤z)(t:ℝ):
    t∈interior (integrableExpSet (ins z) (law n z)):=by
  have E:integrableExpSet (ins z) (law n z)=univ:=by
    ext s;simp [integrableExpSet,law_all_exp n Z s]
  rw [E,interior_univ];simp

theorem actual_mgf(n:ℕ){z:ℝ}(Z:0≤z)(t:ℝ):
    mgf (ins z) (law n z) t=areaSource n z t:=by
  have P:0<associatedAtNeg (n+1) z:=assoc_positive (by omega) Z
  have S:0<sourceLoop (n+1) z:=sourceLoop_positive (by omega) Z
  have G:mgf (ins z) (law n z) t=gaussianPoly (weightPoly n z) (t*sqrt z):=by
    unfold mgf law gaussianPoly ins w
    rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x:ℝ↦ENNReal.ofReal ((weightPoly n z).eval x))
      (ENNReal.measurable_ofReal.comp (show Continuous (fun x↦(weightPoly n z).eval x) by fun_prop).measurable) (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    change (ENNReal.ofReal (w n z x)).toReal • exp (t*(sqrt z*x))=w n z x*exp (t*sqrt z*x)
    rw [ENNReal.toReal_ofReal (w_pos n Z x).le,smul_eq_mul,show t*(sqrt z*x)=t*sqrt z*x by ring]
  rw [G,tilt_sum]
  have Q(m:ℕ):amp n m z*hermiteGram m m (t*sqrt z)=
      exp (z*t^2/2)*(L m (z*t^2)*L (n-m) z)/associatedAtNeg (n+1) z:=by
    have H:=orbital_laguerre m (t*sqrt z)
    unfold orbital at H
    rw [show (t*sqrt z)^2=z*t^2 by rw [mul_pow,sq_sqrt Z];ring] at H
    change hermiteGram m m (t*sqrt z)/(m.factorial:ℝ)=exp (z*t^2/2)*L m (z*t^2) at H
    unfold amp
    rw [show L (n-m) z/(associatedAtNeg (n+1) z*(m.factorial:ℝ))*hermiteGram m m (t*sqrt z)=
      L (n-m) z/associatedAtNeg (n+1) z*(hermiteGram m m (t*sqrt z)/(m.factorial:ℝ)) by ring,H]
    ring
  simp_rw [Q]
  rw [←Finset.sum_div,←mul_sum,←addition]
  unfold areaSource sourceLoop
  rw [show z*(1+t^2)/2=z/2+z*t^2/2 by ring,exp_add,show z*(1+t^2)=z*t^2+z by ring]
  field_simp [P.ne',exp_ne_zero,show ((n+1:ℕ):ℝ)≠0 by exact_mod_cast Nat.succ_ne_zero n] <;> ring

theorem measured_circle_binding(n:ℕ){z:ℝ}(Z:0≤z)(t:ℝ):
    areaSource n z t=
      circleU (n+1) (4*((n+1:ℕ):ℝ)*z*(1+t^2))/circleU (n+1) (4*((n+1:ℕ):ℝ)*z):=by
  unfold areaSource
  rw [circleU_eq _ (by positivity),circleU_eq _ (by positivity)]
  simp only [show 4*((n+1:ℕ):ℝ)*z*(1+t^2)/(4*((n+1:ℕ):ℝ))=z*(1+t^2) by
    field_simp [show ((n+1:ℕ):ℝ)≠0 by exact_mod_cast Nat.succ_ne_zero n],
    show 4*((n+1:ℕ):ℝ)*z/(4*((n+1:ℕ):ℝ))=z by field_simp [show ((n+1:ℕ):ℝ)≠0 by exact_mod_cast Nat.succ_ne_zero n]]

theorem all_source_jets(n:ℕ){z:ℝ}(Z:0≤z)(k:ℕ)(t:ℝ):
    iteratedDeriv k (areaSource n z) t=∫x,(ins z x)^k*exp (t*ins z x) ∂law n z:=by
  rw [←show mgf (ins z) (law n z)=areaSource n z from funext (actual_mgf n Z)]
  exact iteratedDeriv_mgf (all_exp_domain n Z t) k
theorem unit_mass(n:ℕ){z:ℝ}(Z:0≤z):(law n z).real univ=1:=by
  have H:=actual_mgf n Z 0
  simpa [mgf_zero',areaSource,(sourceLoop_positive (show 0<n+1 by omega) Z).ne'] using H
#print axioms actual_mgf
#print axioms measured_circle_binding
#print axioms all_source_jets
#print axioms unit_mass
end AdS5CFT4.Localization.DefectUArea
