import AdS5CFT4.Localization.Filling
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
/-! # Independent Stirling derivation of the actual rank-dimension entropy
For a general interior filling ν, use the three ORIGINAL factorials
in Nat.choose. All logarithmic corrections vanish after normalizing
by N. This removes the artificial dependence of the winding Laguerre
estimate on the entire antisymmetric representation planar limit.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DirectBinomialEntropy
open CanonicalObservable

def rem(n:ℕ):ℝ:=log (Stirling.stirlingSeq n)+log (2*(n:ℝ))/2

theorem factorial_log {n:ℕ}(N:0<n):
    log (n.factorial:ℝ)=(n:ℝ)*(log (n:ℝ)-1)+rem n:=by
  have P:0<(n:ℝ):=by exact_mod_cast N
  have H:=Stirling.log_stirlingSeq_formula n
  rw [log_div P.ne' (exp_pos _).ne',log_exp] at H
  unfold rem
  linarith

theorem rem_limit:Tendsto (fun n:ℕ ↦rem n/(n:ℝ)) atTop (𝓝 0):=by
  have A: Tendsto (fun n:ℕ ↦log (Stirling.stirlingSeq n)) atTop (𝓝 (log (sqrt π))):=
    Stirling.tendsto_stirlingSeq_sqrt_pi.log (sqrt_pos.2 pi_pos).ne'
  have inv:=tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have T := (tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have Z:Tendsto (fun n:ℕ ↦log (n:ℝ)/n) atTop (𝓝 0):=by simpa [Function.comp_def] using T
  have C:=((tendsto_const_nhds (x:=log 2)).mul inv).add Z
  have L: Tendsto (fun n:ℕ ↦log (2*(n:ℝ))/n) atTop (𝓝 0):=by
    simp only [mul_zero,zero_add] at C
    apply C.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
    have P:0<(n:ℝ):=by exact_mod_cast N
    rw [log_mul (by norm_num : (2:ℝ)≠0) P.ne']
    ring
  have H: Tendsto (fun n:ℕ ↦log (Stirling.stirlingSeq n)*(1/n)+ (log (2*(n:ℝ))/n)/2)
      atTop (𝓝 (log (sqrt π)*0+0/2)):=(A.mul inv).add (L.div_const 2)
  simp only [mul_zero,zero_div,add_zero] at H
  apply H.congr'
  filter_upwards with n
  unfold rem
  ring

theorem choose_exact {N j:ℕ}(J:0<j)(K:j<N):
    log (N.choose j:ℝ)/N=binEntropy (filling N j)+rem N/N-
      filling N j*(rem j/j)-(1-filling N j)*(rem (N-j)/(N-j:ℕ)):=by
  have P:0<(N:ℝ):=by exact_mod_cast (J.trans K)
  have Q:0<(j:ℝ):=by exact_mod_cast J
  have R:0<((N-j:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt K
  have S:(j:ℝ)+((N-j:ℕ):ℝ)=N:=by rw [Nat.cast_sub K.le];ring
  have F:0<filling N j:=div_pos Q P
  have F1:1-filling N j=((N-j:ℕ):ℝ)/N:=by unfold filling;rw [Nat.cast_sub K.le];field_simp <;>ring
  have G:0<1-filling N j:=by rw [F1];positivity
  have E:(N.choose j:ℝ)*(j.factorial:ℝ)*((N-j).factorial:ℝ)=(N.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial K.le
  have I:0<(N.choose j:ℝ):=by exact_mod_cast Nat.choose_pos K.le
  have H:=congrArg log E
  rw [log_mul (mul_pos I (by positivity)).ne' (by positivity),log_mul I.ne' (by positivity),
    factorial_log (J.trans K),factorial_log J,factorial_log (Nat.sub_pos_of_lt K)] at H
  have A:log (filling N j)=log (j:ℝ)-log (N:ℝ):=by unfold filling;rw [log_div Q.ne' P.ne']
  have B:log (1-filling N j)=log ((N-j:ℕ):ℝ)-log (N:ℝ):=by rw [F1,log_div R.ne' P.ne']
  have E0:log (N.choose j:ℝ)=(N:ℝ)*binEntropy (filling N j)+rem N-rem j-rem (N-j):=by
    rw [binEntropy,log_inv,log_inv,A,B,F1]
    unfold filling
    rw [show (N:ℝ)*(j/N*(-(log (j:ℝ)-log (N:ℝ)))+((N-j:ℕ):ℝ)/N*(-(log ((N-j:ℕ):ℝ)-log (N:ℝ))))=
      -(j:ℝ)*log (j:ℝ)-((N-j:ℕ):ℝ)*log ((N-j:ℕ):ℝ)+(N:ℝ)*log (N:ℝ) by
      field_simp [P.ne']
      linear_combination log (N:ℝ)*S]
    linarith only [H,S]
  rw [E0,F1]
  unfold filling
  field_simp [P.ne',Q.ne',R.ne'] <;>ring

theorem fraction_atTop (j:ℕ→ℕ){ν:ℝ}(P:0<ν)
    (T:Tendsto (fun N ↦filling N (j N)) atTop (𝓝 ν)):
    Tendsto j atTop atTop:=by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  rw [tendsto_atTop]
  intro b
  have Q:∀ᶠN:ℕ in atTop,(2*max b 0)/ν≤(N:ℝ):=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop _
  filter_upwards [Q,T.eventually (lt_mem_nhds (show ν/2<ν by linarith)),eventually_gt_atTop (0:ℕ)] with N H F N0
  have n:0<(N:ℝ):=by positivity
  have A:(ν/2)*(N:ℝ)<(j N:ℝ):=(lt_div_iff₀ n).1 F
  have B:2*max b 0≤(N:ℝ)*ν:=(div_le_iff₀ P).1 H
  have C:b≤max b 0:=le_max_left _ _
  linarith

theorem choose_rate {ν:ℝ}(P:0<ν)(Q:ν<1)(j:ℕ→ℕ)
    (K:∀N,j N≤N)(T:Tendsto (fun N ↦filling N (j N)) atTop (𝓝 ν)):
    Tendsto (fun N:ℕ ↦log (N.choose (j N):ℝ)/N) atTop (𝓝 (binEntropy ν)):=by
  have U:Tendsto (fun N ↦filling N (N-j N)) atTop (𝓝 (1-ν)):=by
    apply (tendsto_const_nhds.sub T).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
    unfold filling
    rw [Nat.cast_sub (K N)]
    field_simp [show (N:ℝ)≠0 by positivity] <;>ring
  have A:=fraction_atTop j P T
  have B:=fraction_atTop (fun N ↦N-j N) (sub_pos.mpr Q) U
  have H:=((binEntropy_continuous.continuousAt.tendsto.comp T).add rem_limit).sub (T.mul (rem_limit.comp A))
  have I:=H.sub (((tendsto_const_nhds (x:=(1:ℝ))).sub T).mul (rem_limit.comp B))
  simp only [add_zero,mul_zero,sub_zero] at I
  apply I.congr'
  filter_upwards [A.eventually_gt_atTop 0,B.eventually_gt_atTop 0] with N J M
  have L:j N<N:=Nat.lt_of_sub_pos M
  exact (choose_exact J L).symm

#print axioms choose_exact
#print axioms choose_rate
end AdS5CFT4.Localization.DirectBinomialEntropy
