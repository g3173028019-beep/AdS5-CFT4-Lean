import AdS5CFT4.Protected.StressTensorProjector
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! # The 20′ scalar potential of gauged five-dimensional supergravity
Input is the 5d SL(6)/SO(6) Lagrangian of Cvetič et al.,
hep-th/0003103, equations (8),(9), L=1. The external null tensors are
complex polarizations of its real symmetric traceless scalar coordinates.
We expand the actual exponential and original potential rather than
assigning independent cubic/quartic constants, without assuming the
ten-dimensional nonlinear consistent reduction as a Lean theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar
open BigOperators Matrix NormedSpace
open scoped Matrix.Norms.Operator
abbrev M:=Matrix (Fin 6) (Fin 6) ℂ
def E (X:M) (n:ℕ):M:=((n.factorial:ℂ)⁻¹) • X^n
def potential (X:M):ℂ:=(exp X*exp X).trace-(exp X).trace^2/2
def coef (X:M) (n:ℕ):ℂ:=(E ((2:ℂ) • X) n).trace-
  (∑ i ∈ Finset.range (n+1),(E X i).trace*(E X (n-i)).trace)/2
def traceCL:M→L[ℂ] ℂ:=(Matrix.traceLinearMap (Fin 6) ℂ ℂ).toContinuousLinearMap
lemma exp_terms (X:M):HasSum (fun n=>(E X n).trace) (exp X).trace:=
  (exp_series_hasSum_exp' (𝕂:=ℂ) X).map traceCL.toAddMonoidHom traceCL.continuous
theorem true_potential (X:M):HasSum (coef X) (potential X):=by
  let f:=fun n=>(E X n).trace
  have F:HasSum f (exp X).trace:=exp_terms X
  have SS:=summable_sum_mul_range_of_summable_norm' F.summable.norm F.summable F.summable.norm F.summable
  have V:HasSum (fun n=>∑ i ∈ Finset.range (n+1),f i*f (n-i)) ((exp X).trace^2):=by
    rw [sq,←F.tsum_eq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm F.summable.norm F.summable.norm];exact SS.hasSum
  have H:exp ((2:ℂ) • X)=exp X*exp X:=by rw [two_smul];exact Matrix.exp_add_of_commute _ _ (Commute.refl _)
  have C:HasSum (fun n=>(E ((2:ℂ) • X) n).trace) (exp X*exp X).trace:=H ▸ exp_terms ((2:ℂ) • X)
  exact C.sub (V.div_const 2)
lemma homogeneous (t:ℂ) (X:M) (n:ℕ):E (t • X) n=t^n • E X n:=by unfold E;rw [smul_pow,smul_comm]
lemma potential_coefficient (n:ℕ) (t:ℂ) (X:M):coef (t • X) n=t^n*coef X n:=by
  unfold coef;rw [smul_comm (2:ℂ) t X,homogeneous,trace_smul,smul_eq_mul,mul_sub,←mul_div_assoc,Finset.mul_sum]
  congr 2;apply Finset.sum_congr rfl;intro i hi
  have e:i+(n-i)=n:=by have:=Finset.mem_range.mp hi;omega
  have g:t^n=t^i*t^(n-i):=by rw [←pow_add,e]
  rw [homogeneous,homogeneous,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,g];ring
theorem actual_radius (t:ℂ) (X:M):HasSum (fun n=>t^n*coef X n) (potential (t • X)):=by
  have eq:coef (t • X)=fun n=>t^n*coef X n:=funext (fun n=>potential_coefficient n t X)
  rw [←eq];exact true_potential _
theorem potential_jets (X:M) (h:X.trace=0):
    coef X 0= -12 ∧ coef X 1=0 ∧ coef X 2= -(X^2).trace ∧
    coef X 3=(X^3).trace/3 ∧ coef X 4=(5/12:ℂ)*(X^4).trace-(X^2).trace^2/8:=by
  unfold coef E
  norm_num [Finset.sum_range_succ,Nat.factorial,smul_pow,trace_smul,smul_eq_mul,h,Matrix.trace_one]
  <;> constructor <;> ring_nf <;> simp
end AdS5CFT4.Protected.GaugedScalar
#print axioms AdS5CFT4.Protected.GaugedScalar.actual_radius
#print axioms AdS5CFT4.Protected.GaugedScalar.potential_jets
