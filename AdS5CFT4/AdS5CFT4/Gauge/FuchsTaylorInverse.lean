import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.GroupWithZero.Units.Basic
/-! A finite-dimensional complex Fuchs system with all positive
Taylor shifts injective has bounded inverse shift operators.
For sufficiently large n the original equation n y−A y=x
itself gives ‖y‖≤‖x‖; no guessed uniform bound on eigenvectors
or normality of the residue matrix. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Complex Finset
open scoped BigOperators
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
abbrev End(E:Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]:=E→L[ℂ]E
def shift(A:End E)(n:ℕ):End E:=(n:ℂ) • 1-A
def invShift(A:End E)(n:ℕ):End E:=Ring.inverse (shift A (n+1))
theorem end_unit_of_injective(A:End E)(I:Function.Injective A):IsUnit A:=by
  let B:=LinearEquiv.ofInjectiveEndo A.toLinearMap I
  let C:=B.toContinuousLinearEquiv
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℂ E).symm C,?_⟩
  ext v;rfl
theorem shift_injective(A:End E)(n:ℕ)(K:∀v:E,A v=(n:ℂ) • v→v=0):
    Function.Injective (shift A n):=by
  intro a b H
  have N:shift A n (a-b)=0:=by rw [map_sub,H,sub_self]
  have V:A (a-b)=(n:ℂ) • (a-b):=by
    change (n:ℂ) • (a-b)-A (a-b)=0 at N
    exact (sub_eq_zero.mp N).symm
  exact sub_eq_zero.mp (K (a-b) V)
theorem inv_shift_read(A:End E)(n:ℕ)(U:IsUnit (shift A (n+1)))(x:E):
    ((n+1:ℕ):ℂ) • invShift A n x-A (invShift A n x)=x:=by
  have H:=Ring.mul_inverse_cancel (shift A (n+1)) U
  change shift A (n+1)*invShift A n=1 at H
  exact congrArg (fun F:End E=>F x) H
theorem inv_shift_large(A:End E)(n:ℕ)(U:IsUnit (shift A (n+1)))(H:‖A‖+1≤((n+1:ℕ):ℝ)):
    ‖invShift A n‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let y:=invShift A n x
  have E:((n+1:ℕ):ℂ) • y=x+A y:=eq_add_of_sub_eq (inv_shift_read A n U x)
  have B:((n+1:ℕ):ℝ)*‖y‖≤‖x‖+‖A‖*‖y‖:=by
    have T:=congrArg norm E
    rw [norm_smul,Complex.norm_natCast] at T
    rw [T]
    exact (norm_add_le _ _).trans (add_le_add_right (A.le_opNorm y) _)
  have K:‖y‖≤‖x‖:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (norm_nonneg y)]
  simpa [y] using K
theorem inv_shift_uniform(A:End E)(U:∀n≥1,IsUnit (shift A n)):
    ∃K:ℝ,1≤K∧∀n:ℕ,‖invShift A n‖≤K:=by
  obtain ⟨N,HN⟩:=exists_nat_gt (‖A‖+1)
  let K:=1+∑j∈range N,‖invShift A j‖
  have K1:1≤K:=by unfold K;exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>norm_nonneg _))
  refine ⟨K,K1,?_⟩
  intro n
  by_cases hn:n<N
  · have E:‖invShift A n‖≤∑j∈range N,‖invShift A j‖:=
      Finset.single_le_sum (fun j _=>norm_nonneg _) (mem_range.mpr hn)
    unfold K;linarith
  · have F:(N:ℝ)≤n:=by exact_mod_cast Nat.le_of_not_gt hn
    exact (inv_shift_large A n (U _ (by omega)) (by push_cast;linarith)).trans K1
#print axioms end_unit_of_injective
#print axioms inv_shift_uniform
end AdS5CFT4.Gauge.FuchsTaylor
