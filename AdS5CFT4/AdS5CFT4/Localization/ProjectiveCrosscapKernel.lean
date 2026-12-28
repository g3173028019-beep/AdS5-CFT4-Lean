import AdS5CFT4.Localization.ProjectiveCrosscapPhase
import AdS5CFT4.Localization.BoundaryNeumannWeyl
/-! Regular rational / hyperbolic Weyl ratio and the true scaled
lens-sector roots, including their collision extensions. -/
open Real Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.ProjectiveCrosscap
open WallRootLimit (rootProd)
def q(d:ℝ):ℝ:=(dslope (fun x:ℝ↦2*sinh (π*x)) 0 d)⁻¹
theorem q_deriv(d:ℝ):HasDerivAt (fun x:ℝ↦2*sinh (π*x)) (2*π*cosh (π*d)) d:=by
  convert (((hasDerivAt_id' d).const_mul π).sinh.const_mul 2) using 1 <;> ring
theorem q_zero:q 0=(2*π)⁻¹:=by
  rw [q,dslope_same,(q_deriv 0).deriv,mul_zero,cosh_zero,mul_one]
theorem q_at {d:ℝ}(D:d≠0):q d=d/(2*sinh (π*d)):=by
  rw [q,dslope_of_ne _ D,slope]
  simp only [vsub_eq_sub,mul_zero,sinh_zero,sub_zero,smul_eq_mul,div_eq_mul_inv]
  rw [_root_.mul_inv_rev,_root_.inv_inv]
  ring
theorem q_pos(d:ℝ):0<q d:=by
  by_cases D:d=0
  · rw [D,q_zero];positivity
  · rw [q_at D]
    rcases lt_or_gt_of_ne D with A|A
    · exact div_pos_of_neg_of_neg A (mul_neg_of_pos_of_neg (by norm_num)
        (sinh_neg_iff.mpr (mul_neg_of_pos_of_neg pi_pos A)))
    · exact div_pos A (mul_pos (by norm_num) (sinh_pos_iff.mpr (mul_pos pi_pos A)))
theorem q_cont:Continuous q:=by
  apply continuous_iff_continuousAt.mpr;intro d
  unfold q
  apply ContinuousAt.inv₀
  · by_cases D:d=0
    · subst d;exact continuousAt_dslope_same.mpr (q_deriv 0).differentiableAt
    · exact (continuousAt_dslope_of_ne D).2 (q_deriv d).continuousAt
  · intro E
    have E0:dslope (fun x:ℝ↦2*sinh (π*x)) 0 d=0:=E
    exact (q_pos d).ne' (by unfold q;rw [E0,_root_.inv_zero])
theorem q_bound(d:ℝ):q d≤(2*π)⁻¹:=by
  by_cases D:d=0
  · simp [D,q_zero]
  · have H:=q_pos d
    rw [←abs_of_pos H,q_at D,abs_div,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),
      abs_sinh,abs_mul,abs_of_pos pi_pos]
    have P:0 < |d|:=abs_pos.mpr D
    have Q:0<2*sinh (π*|d|):=mul_pos (by norm_num) (sinh_pos_iff.mpr (mul_pos pi_pos P))
    apply (div_le_iff₀ Q).mpr
    have S:=self_le_sinh_iff.mpr (mul_nonneg pi_pos.le P.le)
    field_simp [pi_ne_zero]
    simpa [mul_comm] using S
def qFactor {n:ℕ}(a:Fin n→ℝ):ℝ:=rootProd (fun i j↦q (a j-a i))
theorem q_ratio {n:ℕ}(a:Fin n→ℝ)(A:Function.Injective a):
    qFactor a=(Matrix.vandermonde a).det/BoundaryNeumann.hyper (2*π) a:=by
  unfold qFactor BoundaryNeumann.hyper rootProd
  rw [Matrix.det_vandermonde];simp_rw [←Finset.filter_lt_eq_Ioi,←prod_div_distrib]
  apply prod_congr rfl;intro i _;apply prod_congr rfl;intro j J
  have I:i<j:=(mem_filter.mp J).2
  rw [q_at (sub_ne_zero.mpr (fun H↦I.ne (A H).symm))]
  congr 3;ring
theorem qFactor_bound {n:ℕ}(a:Fin n→ℝ):0≤qFactor a ∧ qFactor a≤((2*π)⁻¹)^(n.choose 2):=by
  constructor
  · unfold qFactor rootProd;apply prod_nonneg;intro i _;apply prod_nonneg;intro j _;exact (q_pos _).le
  · rw [←WallRootLimit.const];unfold qFactor rootProd
    apply prod_le_prod₀ (fun i _↦prod_nonneg (fun j _↦(q_pos _).le));intro i _
    apply prod_le_prod₀ (fun j _↦(q_pos _).le);intro j _;exact q_bound _
def sameScaled(σ d:ℝ):ℝ:=dslope (fun x:ℝ↦2*sinh (π*x*d/2)) 0 σ
theorem scaledDeriv(d σ:ℝ):
    HasDerivAt (fun x:ℝ↦2*sinh (π*x*d/2)) (π*d*cosh (π*σ*d/2)) σ:=by
  convert ((((hasDerivAt_id' σ).const_mul π).mul_const d).div_const 2).sinh.const_mul 2 using 1 <;> ring
theorem same_zero(d:ℝ):sameScaled 0 d=π*d:=by
  rw [sameScaled,dslope_same,(scaledDeriv d 0).deriv];simp
theorem same_at {σ:ℝ}(S:σ≠0)(d:ℝ):sameScaled σ d=2*sinh (π*σ*d/2)/σ:=by
  rw [sameScaled,dslope_of_ne _ S,slope]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm]
theorem same_cont(d:ℝ):Continuous (fun σ↦sameScaled σ d):=by
  apply continuous_iff_continuousAt.mpr;intro σ
  unfold sameScaled
  by_cases S:σ=0
  · subst σ;exact continuousAt_dslope_same.mpr (scaledDeriv d 0).differentiableAt
  · exact (continuousAt_dslope_of_ne S).2 (scaledDeriv d σ).continuousAt
def rootScaled(σ d:ℝ)(e f:Bool):ℝ:=
  if e=f then (sameScaled σ d)^2 else (2*cosh (π*σ*d/2))^2
theorem root_cont(d:ℝ)(e f:Bool):Continuous (fun σ↦rootScaled σ d e f):=by
  unfold rootScaled
  by_cases H:e=f
  · simp only [H,if_true];exact (same_cont d).pow 2
  · simp only [H,if_false];fun_prop
theorem sinh_exp(x:ℝ):|sinh x|≤|x| *exp |x|:=by
  rw [abs_sinh]
  have H:=Real.add_one_le_exp (-2*|x|)
  have E:sinh |x|=exp |x| *(1-exp (-2*|x|))/2:=by
    rw [sinh_eq,mul_sub,mul_one,←exp_add];congr 2;ring
  rw [E]
  have L:1-exp (-2*|x|)≤2*|x|:=by linarith
  nlinarith only [mul_le_mul_of_nonneg_left L (exp_pos |x|).le]
theorem cosh_exp(x:ℝ):cosh x≤exp |x|:=by
  rw [cosh_eq]
  have X:=exp_le_exp.mpr (le_abs_self x)
  have Y:=exp_le_exp.mpr (neg_le_abs x)
  linarith
theorem scaled_bound {σ:ℝ}(S:0<σ)(T:σ≤1)(d:ℝ)(e f:Bool):
    rootScaled σ d e f≤(π+2)^2*exp ((π+2)*|d|):=by
  have E:|π*σ*d/2|≤π*|d|/2:=by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos S,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right T (mul_nonneg pi_pos.le (abs_nonneg d))]
  have C:=exp_le_exp.mpr E
  have Q:0≤rootScaled σ d e f:=by unfold rootScaled;split <;> positivity
  unfold rootScaled
  by_cases H:e=f
  · rw [if_pos H,same_at S.ne']
    have L:|2*sinh (π*σ*d/2)/σ|≤(π+2)*exp ((π+2)*|d|/2):=by
      rw [abs_div,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_pos S]
      have R:=mul_le_mul_of_nonneg_left (sinh_exp (π*σ*d/2)) (by norm_num:0≤(2:ℝ))
      apply (div_le_iff₀ S).mpr
      apply R.trans
      rw [abs_div,abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos S,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have P:|d|≤exp |d|:=by linarith [add_one_le_exp |d|]
      have J:=mul_le_mul_of_nonneg_right P (exp_pos (π*σ*|d|/2)).le
      rw [←exp_add] at J
      have X:|d|+π*σ*|d|/2≤(π+2)*|d|/2:=by
        nlinarith only [mul_le_mul_of_nonneg_right T (mul_nonneg pi_pos.le (abs_nonneg d))]
      have Y:=J.trans (exp_le_exp.mpr X)
      calc
        _=π*σ*(|d| *exp (π*σ*|d|/2)):=by ring
        _≤π*σ*exp ((π+2)*|d|/2):=mul_le_mul_of_nonneg_left Y (by positivity)
        _≤_:=by nlinarith only [mul_nonneg S.le (exp_pos ((π+2)*|d|/2)).le]
    have F:=pow_le_pow_left₀ (abs_nonneg _) L 2
    rw [sq_abs,mul_pow,←exp_natCast_mul] at F
    convert F using 2 <;> norm_num <;> ring
  · rw [if_neg H]
    have L:2*cosh (π*σ*d/2)≤(π+2)*exp ((π+2)*|d|/2):=by
      have E2:π*|d|/2≤(π+2)*|d|/2:=by nlinarith [abs_nonneg d]
      have J:cosh (π*σ*d/2)≤exp ((π+2)*|d|/2):=(cosh_exp _).trans (C.trans (exp_le_exp.mpr E2))
      nlinarith only [J,mul_nonneg pi_pos.le (exp_pos ((π+2)*|d|/2)).le]
    have F:=pow_le_pow_left₀ (show 0≤2*cosh (π*σ*d/2) by positivity) L 2
    simp_rw [mul_pow,←exp_natCast_mul] at F
    convert F using 2 <;> norm_num <;> ring
#print axioms q_ratio
#print axioms scaled_bound
end AdS5CFT4.Localization.ProjectiveCrosscap
