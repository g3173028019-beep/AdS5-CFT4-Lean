import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Genuinely decaying modified-Bessel K₀ solution via its positive
half-line cosh integral. All derivatives are taken under the actual
unbounded integral with an integrable envelope; the radial ODE and
small argument log constant will be separate theorems. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFMixed
open Real MeasureTheory Set Filter
open scoped Topology

def moment(n:ℕ)(p t:ℝ):ℝ:=cosh t^n*exp (-p*cosh t)
def Kmoment(n:ℕ)(p:ℝ):ℝ:=∫t in Ioi (0:ℝ),moment n p t
def K0(p:ℝ):ℝ:=Kmoment 0 p

theorem cosh_bounds {t:ℝ}(tn:0≤t):exp t/2≤cosh t∧cosh t≤exp t:=by
  rw [cosh_eq]
  have e:exp (-t)≤exp t:=Real.exp_le_exp.mpr (by linarith)
  constructor <;>linarith [exp_nonneg (-t)]

theorem moment_nonneg(n:ℕ)(p t:ℝ):0≤moment n p t:=by unfold moment;positivity [cosh_pos t]
theorem moment_cont(n:ℕ)(p:ℝ):Continuous (moment n p):=by unfold moment;fun_prop

theorem moment_mono(n:ℕ){p q:ℝ}(hp:p≤q)(t:ℝ):moment n q t≤moment n p t:=by
  unfold moment
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [cosh_pos t])) (by positivity [cosh_pos t])

theorem moment_integrable(n:ℕ){p:ℝ}(pp:0<p):IntegrableOn (moment n p) (Ioi (0:ℝ)):=by
  let g:=fun x:ℝ=>x^n*exp (-(p/2)*x)
  have gi:IntegrableOn g (Ioi (0:ℝ)):=by
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(n:ℝ)) (b:=p/2) (by linarith [Nat.cast_nonneg (α:=ℝ) n] :(-1:ℝ)<n) zero_lt_one (half_pos pp)
    simpa [g,rpow_natCast,rpow_one] using h
  have hi:IntegrableOn (fun t:ℝ=>exp t*g (exp t)) (Ioi (0:ℝ)):=by
    apply (integrableOn_comp_exp_Ioi g 0).mpr
    simp only [exp_zero]
    exact gi.mono_set (Ioi_subset_Ioi zero_le_one)
  apply hi.mono' (moment_cont n p).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have tn:0≤t:=(mem_Ioi.mp ht).le
  have cp:=cosh_pos t
  have eb:=cosh_bounds tn
  rw [Real.norm_of_nonneg (moment_nonneg n p t)]
  unfold moment g
  have c:cosh t^n≤(exp t)^n:=pow_le_pow_left₀ cp.le eb.2 n
  have e:exp (-p*cosh t)≤exp (-(p/2)*exp t):=by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left eb.1 pp.le]
  calc _≤(exp t)^n*exp (-(p/2)*exp t):=mul_le_mul c e (exp_nonneg _) (by positivity)
    _≤_:=le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr tn)

theorem moment_jet(n:ℕ)(p t:ℝ):HasDerivAt (fun p=>moment n p t) (-moment (n+1) p t) p:=by
  unfold moment
  apply ((((hasDerivAt_id p).neg.mul_const (cosh t)).exp).const_mul (cosh t^n)).congr_deriv
  simp [pow_succ]
  ring

theorem measured_moment_derivative(n:ℕ){p:ℝ}(pp:0<p):HasDerivAt (Kmoment n) (-Kmoment (n+1) p) p:=by
  let F':ℝ→ℝ→ℝ:=fun p t=> -moment (n+1) p t
  let U:=Ioi (p/2)
  have hu:U∈𝓝 p:=Ioi_mem_nhds (by linarith)
  have meas:∀ᶠq in 𝓝 p,AEStronglyMeasurable (moment n q) (volume.restrict (Ioi (0:ℝ))):=by
    exact Eventually.of_forall (fun q=>(moment_cont n q).aestronglyMeasurable)
  have hme:AEStronglyMeasurable (F' p) (volume.restrict (Ioi (0:ℝ))):=(moment_cont (n+1) p).neg.aestronglyMeasurable
  have b:∀ᵐt ∂volume.restrict (Ioi (0:ℝ)),∀q∈U,‖F' q t‖≤moment (n+1) (p/2) t:=by
    apply Eventually.of_forall
    intro t q hq
    dsimp [F',U] at *
    rw [abs_neg,abs_of_nonneg (moment_nonneg _ _ _)]
    exact moment_mono _ hq.le _
  have d:∀ᵐt ∂volume.restrict (Ioi (0:ℝ)),∀q∈U,HasDerivAt (fun p=>moment n p t) (F' q t) q:=
    Eventually.of_forall (fun t q _=>moment_jet n q t)
  have h:HasDerivAt (Kmoment n) (∫ t in Ioi (0:ℝ),F' p t) p:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=moment n) (F':=F') hu meas (moment_integrable n pp) hme b (moment_integrable (n+1) (half_pos pp)) d).2
  have e:(∫ t in Ioi (0:ℝ),F' p t)= -Kmoment (n+1) p:=by unfold Kmoment F';rw [integral_neg]
  rwa [e] at h

theorem positive_K0 {p:ℝ}(pp:0<p):0<K0 p:=by
  unfold K0 Kmoment
  rw [integral_pos_iff_support_of_nonneg (fun t=>moment_nonneg 0 p t) (moment_integrable 0 pp)]
  have e:Function.support (moment 0 p)=univ:=by
    ext t
    simp [moment,exp_ne_zero]
  rw [e,Measure.restrict_apply_univ]
  simp
#print axioms moment_integrable
#print axioms measured_moment_derivative
#print axioms positive_K0
end AdS5CFT4.Moduli.BFMixed
