import AdS5CFT4.Perturbative.KonishiLadderCrossedLimit

/-! The actual analytic continuation needed at small positive fixed
lightcone x: Li₂(−x/(1−x)) follows from the original power series and
a differential equation on a connected real chart, not a postulated
crossing relation or an assumed leading-log identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter BES
open scoped Topology

theorem li_zero(s:ℕ):Li s 0=0:=by simp [Li,zero_pow (Nat.succ_ne_zero _)]
theorem li_one_log{x:ℝ}(P:|x|<1):Li 1 x= -log (1-x):=by
  unfold Li
  convert (hasSum_pow_div_log_of_abs_lt_one P).tsum_eq using 2
  funext n
  simp [zTerm,div_eq_mul_inv]
theorem li_factor(s:ℕ){x:ℝ}(P:|x|<1):Li s x=x*D s x:=by
  unfold Li D
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ];ring

theorem d_one_log{x:ℝ}(P:|x|<1)(X:x≠0):D 1 x= -log (1-x)/x:=by
  apply (eq_div_iff X).mpr
  rw [mul_comm,←li_factor 1 P,li_one_log P]

def landArg(r:ℝ):ℝ:= -r/(1-r)
def landenSum(r:ℝ):ℝ:=Li 2 (landArg r)+Li 2 r+(log (1-r))^2/2

theorem land_abs{x:ℝ}(L: -(1/3:ℝ)<x)(U:x<1/2):|landArg x|<1:=by
  unfold landArg
  have P:0<1-x:=by linarith
  rw [abs_div,abs_neg,abs_of_pos P,div_lt_one P]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem land_deriv{x:ℝ}(U:x<1/2):HasDerivAt landArg (-(1/(1-x)^2)) x:=by
  have L:= (hasDerivAt_id x).neg
  have M:= (hasDerivAt_id x).const_sub 1
  have E:=L.div M (by linarith:1-x≠0)
  apply E.congr_deriv
  dsimp
  ring

theorem log_sub_deriv{x:ℝ}(U:x<1/2):
    HasDerivAt (fun r:ℝ=>log (1-r)) (-(1/(1-x))) x:=by
  convert (Real.hasDerivAt_log (by linarith:1-x≠0)).comp x
    ((hasDerivAt_id x).const_sub 1) using 1 <;> first | rfl | ring

theorem landen_deriv{x:ℝ}(L: -(1/3:ℝ)<x)(U:x<1/2):
    HasDerivAt landenSum 0 x:=by
  have X:|x|<1:=abs_lt.mpr ⟨by linarith,by linarith⟩
  have A:|landArg x|<1:=land_abs L U
  have T:HasDerivAt landenSum
    (D 1 (landArg x)*(-(1/(1-x)^2))+D 1 x+
      (2*log (1-x)*(-(1/(1-x))))/2)
    x:=by
    have P:=((actual_li_derivative 1 A).comp x (land_deriv U)).add (actual_li_derivative 1 X)
    have Q:=((log_sub_deriv U).pow 2).div_const 2
    convert P.add Q using 1 <;> first | rfl | ring
  apply T.congr_deriv
  by_cases Z:x=0
  · subst x
    simp [landArg]
  · have C:landArg x≠0:=div_ne_zero (neg_ne_zero.mpr Z) (by linarith)
    rw [d_one_log X Z,d_one_log A C]
    have E:1-landArg x=1/(1-x):=by unfold landArg;field_simp [show 1-x≠0 by linarith] <;> ring
    rw [E,one_div,log_inv]
    unfold landArg
    field_simp [Z,show 1-x≠0 by linarith]
    <;> ring

theorem actual_landen{x:ℝ}(L: -(1/3:ℝ)<x)(U:x<1/2):
    Li 2 (landArg x)= -Li 2 x-(log (1-x))^2/2:=by
  have D:∀ y∈Ioo (-(1/3:ℝ)) (1/2),HasDerivAt landenSum 0 y:=
    fun _ h=>landen_deriv h.1 h.2
  have H:=isOpen_Ioo.eqOn_of_deriv_eq (f:=landenSum) (g:=fun _=>0)
    isPreconnected_Ioo
    (fun y h=>(D y h).differentiableAt.differentiableWithinAt)
    (fun y _=>(hasDerivAt_const y (0:ℝ)).differentiableAt.differentiableWithinAt)
    (fun y h=>by rw [(D y h).deriv,(hasDerivAt_const y (0:ℝ)).deriv])
    (show (0:ℝ)∈Ioo (-(1/3:ℝ)) (1/2) by norm_num)
    (by simp [landenSum,landArg,li_zero])
  have E:=H (show x∈Ioo (-(1/3:ℝ)) (1/2) from ⟨L,U⟩)
  unfold landenSum at E
  linarith

#print axioms actual_landen
end AdS5CFT4.Perturbative.KonishiLadder
