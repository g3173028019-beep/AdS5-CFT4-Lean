import AdS5CFT4.Localization.OrdinaryLineSphereVertex
import AdS5CFT4.Protected.RoundFiveLinear
/-! Actual compact S⁵ integration of the selected null harmonic
and its true projected derivative. The moment proof uses the
previous exact spherical Gaussian polar integral, not assigning
the gradient eigenvalue as a mass by convention. -/
noncomputable section
open Real Complex MeasureTheory
open scoped ComplexConjugate BigOperators
namespace AdS5CFT4.Localization.OrdinaryLine
open AdS5CFT4.Protected.RoundFive

def firstPol:Flavor:=![1,0,0]
theorem firstField(s:S):holField firstPol s=s.val 0:=by simp [firstPol,holField,AdS5CFT4.Protected.RoundFive.field,Fin.sum_univ_succ]
theorem firstCov:covariance firstPol firstPol=1:=by simp [firstPol,covariance,Fin.sum_univ_succ]
def normIntegrand(k:ℕ)(s:S):ℝ:=normSq (field k (realPoint s))
def gradIntegrand(k:ℕ)(s:S):ℝ:=∑i:Fin 6,normSq (projected k (realPoint s) i)
def normIntegral(k:ℕ):ℝ:=∫s:S,normIntegrand k s ∂angular
def gradIntegral(k:ℕ):ℝ:=∫s:S,gradIntegrand k s ∂angular

theorem norm_L1(k:ℕ):Integrable (normIntegrand k) angular:=by
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:AdS5CFT4.Protected.RoundFive.T) 1)
  have H:Continuous (fun s:S=>normSq (s.val 0)^k):=by fun_prop
  rw [show normIntegrand k=(fun s:S=>normSq (s.val 0)^k) from funext (fun s=>by simp [normIntegrand,field,base_read,map_pow])]
  exact H.integrable_of_hasCompactSupport (μ:=angular) (HasCompactSupport.of_compactSpace _)

theorem true_moment(k:ℕ):normIntegral k=2*π^3/(((k:ℝ)+1)*((k:ℝ)+2)):=by
  have H:=hol_pair (m:=k) (p:=k) (n:=k) (by omega) firstPol firstPol
  rw [firstCov] at H
  simp only [firstField,if_true,one_pow,mul_one] at H
  have E(s:S):(s.val 0)^k*conj (s.val 0)^k=(normIntegrand k s:ℂ):=by
    unfold normIntegrand field
    rw [base_read,mul_comm,←map_pow,←normSq_eq_conj_mul_self]
  simp_rw [E,mean,integral_complex_ofReal] at H
  change (π:ℂ)⁻¹^3*(normIntegral k:ℂ)=2/((k+2).factorial:ℂ)*(k.factorial:ℂ) at H
  have F:(k.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos k).ne'
  have Z:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  rw [Nat.factorial_succ (k+1),Nat.factorial_succ k] at H
  push_cast at H
  rw [show (k:ℂ)+1+1=(k:ℂ)+2 by ring] at H
  have G:(normIntegral k:ℂ)=2*(π:ℂ)^3/(((k:ℂ)+1)*((k:ℂ)+2)):=by
    field_simp [F,Z,show (k:ℂ)+1≠0 by exact_mod_cast (show 0<(k:ℝ)+1 by positivity).ne',
      show (k:ℂ)+2≠0 by exact_mod_cast (show 0<(k:ℝ)+2 by positivity).ne'] at H ⊢
    linear_combination H
  exact_mod_cast G

theorem norm_pos(k:ℕ):0<normIntegral k:=by rw [true_moment];positivity
theorem grad_L1(k:ℕ):Integrable (gradIntegrand (k+1)) angular:=by
  have E(s:S):gradIntegrand (k+1) s=2*((k:ℝ)+1)^2*normIntegrand k s-((k:ℝ)+1)^2*normIntegrand (k+1) s:=gradient_norm k s
  rw [show gradIntegrand (k+1)=(fun s:S=>2*((k:ℝ)+1)^2*normIntegrand k s-((k:ℝ)+1)^2*normIntegrand (k+1) s) from funext E]
  exact ((norm_L1 k).const_mul _).sub ((norm_L1 (k+1)).const_mul _)

theorem measured_gradient(k:ℕ):gradIntegral (k+1)=((k:ℝ)+1)*((k:ℝ)+5)*normIntegral (k+1):=by
  unfold gradIntegral
  have E(s:S):gradIntegrand (k+1) s=2*((k:ℝ)+1)^2*normIntegrand k s-((k:ℝ)+1)^2*normIntegrand (k+1) s:=gradient_norm k s
  simp_rw [E]
  rw [integral_sub ((norm_L1 k).const_mul _) ((norm_L1 (k+1)).const_mul _),
    integral_const_mul,integral_const_mul]
  change 2*((k:ℝ)+1)^2*normIntegral k-((k:ℝ)+1)^2*normIntegral (k+1)=_
  rw [true_moment,true_moment]
  push_cast
  field_simp [show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity,
    show (k:ℝ)+1+1≠0 by positivity,show (k:ℝ)+1+2≠0 by positivity]
  <;>ring

#print axioms norm_L1
#print axioms true_moment
#print axioms grad_L1
#print axioms measured_gradient
end AdS5CFT4.Localization.OrdinaryLine
