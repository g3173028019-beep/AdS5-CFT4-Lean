import AdS5CFT4.Moduli.LLMBargmannSea
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! Genuine finite-N coherent Bargmann radial moments, before
taking the large-N geometry. The factorial ratio is exact for
the normalized complex Gaussian measure, not the same as a
sharp classical occupation cell. This reuses the archived 4/3
actual complex Gaussian radial integral only (not its field theory). -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.QuantumMoments
open Real Set MeasureTheory Finset
open AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments (radial radial_integral radial_integrable)
open scoped BigOperators

theorem radial_factorial(n:ℕ):
    (∫z:ℂ,radial (2*n) z)=Real.pi*n.factorial:=by
  rw [radial_integral,show (((2*n:ℕ):ℝ)+2)/2=(n:ℝ)+1 by push_cast;ring,Real.Gamma_nat_eq_factorial]

theorem one_weight(k n:ℕ)(z:ℂ):
    ‖z‖^(2*k)*weight (‖z‖^2) n=radial (2*(k+n)) z/n.factorial:=by
  unfold weight radial
  calc
    _=(‖z‖^(2*k)*(‖z‖^2)^n)*exp (-(‖z‖^2))/n.factorial:=by ring
    _=_:=by rw [←pow_mul,←pow_add,Nat.mul_add]

theorem one_int(k n:ℕ):Integrable (fun z:ℂ=>‖z‖^(2*k)*weight (‖z‖^2) n):=by
  simp_rw [one_weight]
  exact (radial_integrable (2*(k+n))).div_const _

def moment(S:Finset ℕ)(k:ℕ):ℝ:=(∫z:ℂ,‖z‖^(2*k)*coherentFill S z)/Real.pi

theorem measured_factorial(S:Finset ℕ)(k:ℕ):
    moment S k=∑n∈S,((n+1).ascFactorial k:ℝ):=by
  unfold moment
  simp_rw [coherent_trace,Finset.mul_sum]
  rw [integral_finsetSum _ (fun n _=>one_int k n)]
  simp_rw [one_weight,integral_div,radial_factorial]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.add_comm k n]
  have E:=Nat.factorial_mul_ascFactorial n k
  have F:(n.factorial:ℝ)*((n+1).ascFactorial k:ℝ)=((n+k).factorial:ℝ):=by exact_mod_cast E
  rw [←F]
  field_simp [pi_ne_zero,(by exact_mod_cast Nat.factorial_ne_zero n: (n.factorial:ℝ)≠0)]
  <;>ring

def scaledMoment(S:Finset ℕ)(k:ℕ)(m:ℝ):ℝ:=
  (∫z:ℂ,‖z‖^(2*k)*coherentFill S ((sqrt m:ℝ) • z))/Real.pi

theorem real_scaling(S:Finset ℕ)(k:ℕ){m:ℝ}(M:0<m):
    scaledMoment S k m=moment S k/m^(k+1):=by
  let f:=fun z:ℂ=>‖z‖^(2*k)*coherentFill S z
  have E:=Measure.integral_comp_smul_of_nonneg (volume:Measure ℂ) f (sqrt m) (hR:=sqrt_nonneg _)
  simp only [Complex.finrank_real_complex,sq_sqrt M.le,smul_eq_mul] at E
  have P(z:ℂ):f ((sqrt m:ℝ) • z)=m^k*(‖z‖^(2*k)*coherentFill S ((sqrt m:ℝ) • z)):=by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,
      show (sqrt m)^(2*k)=m^k by rw [pow_mul,sq_sqrt M.le]]
    ring
  simp_rw [P] at E
  rw [integral_const_mul] at E
  unfold moment scaledMoment
  change m^k*(∫z:ℂ,‖z‖^(2*k)*coherentFill S ((sqrt m:ℝ) • z))=
    m⁻¹*(∫z:ℂ,‖z‖^(2*k)*coherentFill S z) at E
  field_simp [M.ne']
  rw [pow_succ]
  field_simp [M.ne'] at E
  nlinarith only [E]

#print axioms measured_factorial
#print axioms real_scaling
end AdS5CFT4.Moduli.LLM.QuantumMoments
