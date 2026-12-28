import AdS5CFT4.Perturbative.XXXCountingPhase
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # The literal finite-chain counting derivative.
There is no thermodynamic substitution in the derivative: all M scattering
terms remain the exact finite root sum. A contiguous interval of no-hole
quantum numbers has the exact integrated counting density. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.Counting
open Real Finset MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def kernel (a u:ℝ):ℝ:=a/(π*(a^2+u^2))
def countDensity (L M:ℕ) (roots:Fin M→ℝ) (u:ℝ):ℝ:=
    kernel (1/2) u-(∑ j,kernel 1 (u-roots j))/(L:ℝ)
theorem phase_derivative {a:ℝ} (A:0<a) (u:ℝ):HasDerivAt (theta a) (2*a/(a^2+u^2)) u:=by
  have H:HasDerivAt (fun x:ℝ=>x/a) (1/a) u:=(hasDerivAt_id u).div_const a
  have D:=((Real.hasDerivAt_arctan (u/a)).comp u H).const_mul 2
  convert D using 1
  · rfl
  · field_simp [A.ne',show a^2+u^2≠0 by positivity,show 1+(u/a)^2≠0 by positivity] <;>ring
theorem kernel_cont {a:ℝ} (A:0<a):Continuous (kernel a):=by unfold kernel; fun_prop (disch:=intro x;positivity)
theorem count_density_cont (L M:ℕ) (roots:Fin M→ℝ):Continuous (countDensity L M roots):=by
  unfold countDensity
  exact (kernel_cont (by norm_num : (0:ℝ)<1/2)).sub
    ((continuous_finsetSum _ fun j _ => (kernel_cont one_pos).comp (continuous_id.sub continuous_const)).div_const _)
theorem exact_derivative {L M:ℕ} (HL:0<L) (roots:Fin M→ℝ) (u:ℝ):
    HasDerivAt (fun x=>counting L M roots x/L) (countDensity L M roots u) u:=by
  have K:∀ j:Fin M,HasDerivAt (fun x=>theta 1 (x-roots j)) (2*1/(1^2+(u-roots j)^2)) u:=by
    intro j
    have D:HasDerivAt (fun x:ℝ=>x-roots j) 1 u:=(hasDerivAt_id u).sub_const (roots j)
    convert (phase_derivative (a:=1) one_pos (u-roots j)).comp u D using 1 <;> first | rfl | ring | simp
  have S:=HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => K j
  have D:=(((phase_derivative (by norm_num : (0:ℝ)<1/2) u).const_mul (L:ℝ)).sub S).div_const (2*π)
  have E:countDensity L M roots u=(((L:ℝ)*(2*(1/2)/( (1/2)^2+u^2)) - ∑ j:Fin M,2*1/(1^2+(u-roots j)^2))/(2*π))/(L:ℝ):=by
    unfold countDensity kernel
    have H:(L:ℝ)≠0:=Nat.cast_ne_zero.mpr HL.ne'
    rw [show (∑ j:Fin M,1/(π*(1^2+(u-roots j)^2))) =
        (∑ j:Fin M,2*1/(1^2+(u-roots j)^2))/(2*π) by
      rw [Finset.sum_div];apply Finset.sum_congr rfl;intro j _
      field_simp [Real.pi_ne_zero,show (1:ℝ)^2+(u-roots j)^2≠0 by positivity] <;>ring]
    field_simp [H,Real.pi_ne_zero,show (1/2:ℝ)^2+u^2≠0 by positivity] <;>ring
  rw [E]
  exact D.div_const _
theorem count_integral {L M:ℕ} (HL:0<L) (roots:Fin M→ℝ) (a b:ℝ):
    (∫x in a..b,countDensity L M roots x)=
       (counting L M roots b-counting L M roots a)/(L:ℝ):=by
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => exact_derivative HL roots x) ((count_density_cont L M roots).intervalIntegrable a b)
  rw [H];ring
theorem contiguous_quantum_readout {L M:ℕ} (HL:0<L) (roots:Fin M→ℝ) (i j:Fin M)
    (noHoles:counting L M roots (roots j)-counting L M roots (roots i)=(j:ℝ)-(i:ℝ)):
    (∫x in roots i..roots j,countDensity L M roots x)=((j:ℝ)-(i:ℝ))/(L:ℝ):=by
  rw [count_integral HL,noHoles]
end AdS5CFT4.Perturbative.XXX.Counting
#print axioms AdS5CFT4.Perturbative.XXX.Counting.contiguous_quantum_readout
