import AdS5CFT4.Localization.DGWRankLattice
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Genuine Laplace-cell derivatives at arbitrary finite rank
The coefficient bound from the exact polynomial is independent of
the local heat parameter. All differentiated integrands are dominated
near a positive parameter by the actual integrable Gamma envelopes.
Thus every fixed Laplace-cell derivative is justified before using
any hyperbolic or rank differential equation.
-/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWRankHeat
open DGWRankPolynomial DGWRankLattice
abbrev mu:Measure ℝ:=volume.restrict (Ioi 0)
def integrand(n k:ℕ)(u t:ℝ):ℝ:=B n t*(-t)^k*exp (-u*t)
def heat(n k:ℕ)(u:ℝ):ℝ:=∫t in Ioi (0:ℝ),integrand n k u t
def envelope(n k:ℕ)(u t:ℝ):ℝ:=coefficientMass n*(t^(k+1)*exp (-u*t))
theorem meas(n k:ℕ)(u:ℝ):Measurable (integrand n k u):=by unfold integrand B;fun_prop
theorem envelope_i(n k:ℕ){u:ℝ}(U:0 < u):Integrable (envelope n k u) mu:=by
  have A:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=((k+1:ℕ):ℝ))
    (by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]) (by norm_num) U
  simp only [rpow_natCast,rpow_one] at A
  exact A.const_mul _
theorem envelope_bound {n:ℕ}(N:2≤n)(k:ℕ){l u t:ℝ}(U:l≤u)(T:0≤t):
    ‖integrand n k u t‖ ≤envelope n k l t:=by
  unfold integrand envelope
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg T,abs_of_pos (exp_pos _)]
  have E:exp (-u*t)≤exp (-l*t):=exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr U) T])
  calc _≤coefficientMass n*t*t^k*exp (-l*t):=
        mul_le_mul (mul_le_mul_of_nonneg_right (B_linear N T) (pow_nonneg T _)) E (exp_pos _).le (mul_nonneg (mul_nonneg (mass_nonneg _) T) (pow_nonneg T _))
       _=_:=by rw [pow_succ'];ring
theorem heat_i {n:ℕ}(N:2≤n)(k:ℕ){u:ℝ}(U:0 < u):
    Integrable (integrand n k u) mu:=by
  apply (envelope_i n k U).mono' (meas n k u).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact envelope_bound N k le_rfl T.out.le
theorem integrand_D(n k:ℕ)(t u:ℝ):
    HasDerivAt (fun z ↦integrand n k z t) (integrand n (k+1) u t) u:=by
  unfold integrand
  convert (((hasDerivAt_id u).const_mul (-t)).exp.const_mul (B n t*(-t)^k)) using 1
  · funext z;dsimp;rw [show -z*t= -t*z by ring]
  · rw [pow_succ];simp only [id_eq];rw [show -u*t= -t*u by ring];ring
theorem heat_D {n:ℕ}(N:2≤n)(k:ℕ){u:ℝ}(U:0 < u):HasDerivAt (heat n k) (heat n (k+1) u) u:=by
  have L:0 < u/2:=by positivity
  have D:∀ᵐ t ∂mu, ∀v∈Ici (u/2),‖integrand n (k+1) v t‖≤envelope n (k+1) (u/2) t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    intro v V;exact envelope_bound N (k+1) V T.out.le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun v t ↦integrand n k v t) (F':=fun v t ↦integrand n (k+1) v t)
    (Ici_mem_nhds (show u/2 < u by linarith))
    (Eventually.of_forall (fun v ↦(meas n k v).aestronglyMeasurable))
    (heat_i N k U) (heat_i N (k+1) U).aestronglyMeasurable D (envelope_i n (k+1) L)
    (Eventually.of_forall (fun t v _ ↦integrand_D n k t v))).2
theorem heat0_cell {n:ℕ}{u:ℝ}(U:0 < u):heat n 0 u=rankCell n u:=by
  unfold heat rankCell
  rw [if_neg U.ne']
  simp [integrand]
theorem cell_D {n:ℕ}(N:2≤n){u:ℝ}(U:0 < u):HasDerivAt (rankCell n) (heat n 1 u) u:=by
  apply (heat_D N 0 U).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds U] with v V
  exact (heat0_cell V).symm
theorem cell_D2 {n:ℕ}(N:2≤n){u:ℝ}(U:0 < u):
    HasDerivAt (deriv (rankCell n)) (heat n 2 u) u:=by
  apply (heat_D N 1 U).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds U] with v V
  exact (cell_D N V).deriv
theorem moment_integral(k:ℕ){u:ℝ}(U:0 < u):
    (∫t in Ioi (0:ℝ), t^(k+1)*exp (-u*t))=((k+1).factorial:ℝ)/u^(k+2):=by
  have E:=integral_rpow_mul_exp_neg_mul_Ioi (a:=((k+2:ℕ):ℝ)) (by positivity) U
  have A:((k+2:ℕ):ℝ)-1=((k+1:ℕ):ℝ):=by push_cast;ring
  rw [A] at E
  simp only [rpow_natCast] at E
  have G:Gamma ((k+2:ℕ):ℝ)=((k+1).factorial:ℝ):=by
    rw [show (k+2:ℕ)=(k+1)+1 by omega,Nat.cast_add,Nat.cast_one,Gamma_nat_eq_factorial]
  rw [G,one_div,inv_pow] at E
  rw [show (fun t:ℝ ↦t^(k+1)*exp (-u*t))=(fun t ↦t^(k+1)*exp (-(u*t))) by funext t;rw [neg_mul]]
  exact E.trans (by ring)
theorem moment_bound {n:ℕ}(N:2≤n)(k:ℕ){u:ℝ}(U:0 < u):
    |heat n k u|≤coefficientMass n*((k+1).factorial:ℝ)/u^(k+2):=by
  unfold heat
  apply (abs_integral_le_integral_abs).trans
  calc _≤∫t in Ioi (0:ℝ),envelope n k u t:=by
         apply integral_mono_ae (heat_i N k U).abs (envelope_i n k U)
         filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
         simpa only [Real.norm_eq_abs] using envelope_bound N k le_rfl T.out.le
       _=_:=by unfold envelope;rw [integral_const_mul,moment_integral k U];ring
#print axioms heat_D
#print axioms cell_D2
#print axioms moment_bound
end AdS5CFT4.Localization.DGWRankHeat
