import AdS5CFT4.Perturbative.TwistTwoContinuedH1
import Mathlib.Analysis.Normed.Group.Tannery
/-! # The signed depth-two continued tail at S=−1+w
The even-signature continuation of S_{−2,1}(S) is its infinite Euler
sum minus the alternating tail of continued H(S+k+1)/(S+k+1)^2.
The k=0 term at the first negative-spin pole is separated exactly.
The remaining family has a positive summable majorant using true H
monotonicity and the already evaluated Euler row family. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Set
open scoped Topology BigOperators

def tailMode(w:ℝ)(n:ℕ):ℝ:=chi n*HC (pos n+w)/(pos n+w)^2
def tail(w:ℝ):ℝ:=∑'n,tailMode w n

theorem tail_bound {w:ℝ}(W:0≤w)(U:w≤1)(n:ℕ):
    |tailMode w n|≤R n+cube n:=by
  have P:=pos_pos n
  have H0:=HC_nonneg (by positivity:0≤pos n+w)
  have H1:HC (pos n+w)≤H (n+2):=by
    rw [←HC_nat (n+2)]
    apply HC_mono (by positivity)
    unfold pos;push_cast;linarith
  unfold tailMode
  rw [abs_div,abs_mul,chi_abs,one_mul,abs_of_nonneg H0,abs_of_nonneg (sq_nonneg _)]
  calc
    _≤HC (pos n+w)/(pos n)^2:=div_le_div_of_nonneg_left H0 (by positivity)
      (by nlinarith [mul_nonneg P.le W])
    _≤H (n+2)/(pos n)^2:=div_le_div_of_nonneg_right H1 (sq_nonneg _)
    _=R n+(1/pos (n+1))/(pos n)^2:=by unfold R;rw [H_succ (n+1)];ring
    _≤R n+cube n:=by
      unfold cube
      apply add_le_add_right
      rw [show 1/pos n^3=(1/pos n)/(pos n^2) by field_simp [P.ne']]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply one_div_le_one_div_of_le P
      unfold pos;push_cast;linarith

theorem tail_summable {w:ℝ}(W:0≤w)(U:w≤1):Summable (tailMode w):=
  ((R_summable.add cube_summable).of_nonneg_of_le (fun n=>abs_nonneg _)
    (tail_bound W U)).of_abs

theorem tail_limit:Tendsto tail nearZero (𝓝 (-(5/8)*Z 3)):=by
  rw [←alternating_harmonic]
  unfold tail
  apply tendsto_tsum_of_dominated_convergence (R_summable.add cube_summable)
  · intro n
    have A: Tendsto (fun w:ℝ=>HC (pos n+w)) nearZero (𝓝 (H (n+1))):=by
      simpa only [pos,Nat.cast_add,Nat.cast_one] using HC_shift_cont (n+1)
    have D:ContinuousAt (fun w:ℝ=>(pos n+w)^2) 0:=by fun_prop
    have C:=(A.div (D.tendsto.mono_left nhdsWithin_le_nhds)
      (by simpa using (pow_ne_zero 2 (pos_pos n).ne'))).const_mul (chi n)
    simpa only [tailMode,R,add_zero,Pi.div_apply,mul_div_assoc] using C
  · filter_upwards [unit_near] with w W n
    simpa only [Real.norm_eq_abs,Pi.add_apply] using tail_bound W.1.le W.2.le n

def nestedCont(w:ℝ):ℝ:=(∑'n,chi n*R n)+HC w/w^2+tail w

theorem nested_regularized:Tendsto (fun w:ℝ=>nestedCont w-Z 2/w) nearZero
    (𝓝 (-(9/4)*Z 3)):=by
  have L:=(HC_second.add tail_limit).add_const (-(5/8)*Z 3)
  rw [show -Z 3+ -(5/8)*Z 3+ -(5/8)*Z 3= -(9/4)*Z 3 by ring] at L
  apply L.congr'
  filter_upwards [pos_near] with w W
  unfold nestedCont
  rw [alternating_harmonic]
  field_simp [W.ne'] <;>ring

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.nested_regularized
