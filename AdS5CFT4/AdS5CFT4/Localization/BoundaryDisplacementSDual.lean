import AdS5CFT4.Localization.BoundaryNeumannDisplacement
import AdS5CFT4.SUSY.RankWeakD5Match
/-! S-dual principal irreducible Nahm pole: use the PHYSICAL
boundary identification supplied by Waddell (6.3). The boundary
free energy is the actual measured Neumann function at dual
coupling, not an independently evaluated Nahm residue. Check
its derivatives and compare the weak divergent displacement to
the independently measured rank-jump collective scalar response. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryNeumann

def dualS(s:ℝ):ℝ:=log (16*π^2)-s
def dualF(n:ℕ)(s:ℝ):ℝ:=freeEnergy n (dualS s)
theorem dual_exp(s:ℝ):exp (dualS s)=16*π^2/exp s:=by
  unfold dualS
  rw [exp_sub,exp_log (by positivity)]
theorem dualD(s:ℝ):HasDerivAt dualS (-1) s:=by
  unfold dualS
  convert (hasDerivAt_const s (log (16*π^2))).fun_sub (hasDerivAt_id' s) using 1
  ring
theorem dual_F_D(n:ℕ)(s:ℝ):HasDerivAt (dualF n) (-response1 n (dualS s)) s:=by
  have H:HasDerivAt (fun s↦freeEnergy n (dualS s)) (response1 n (dualS s)*(-1)) s:=(F_D n (dualS s)).comp s (dualD s)
  change HasDerivAt (fun s↦freeEnergy n (dualS s)) (-response1 n (dualS s)) s
  convert H using 1 <;> ring
theorem dual_derivative(n:ℕ)(s:ℝ):deriv (dualF n) s= -response1 n (dualS s):=(dual_F_D n s).deriv
theorem dual_second(n:ℕ)(s:ℝ):iteratedDeriv 2 (dualF n) s=response2 n (dualS s):=by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,funext (dual_derivative n)]
  have D:=((F_DD n (dualS s)).comp s (dualD s)).neg
  simpa [Function.comp_def] using D.deriv
def CDdual(n:ℕ)(s:ℝ):ℝ:=60/π^4*(central n-iteratedDeriv 2 (dualF n) s)
def b2dual(n:ℕ)(s:ℝ):ℝ:=8*(central n-iteratedDeriv 2 (dualF n) s)
def b1dual(n:ℕ)(s:ℝ):ℝ:=b2dual n s-8*central n/3
theorem exact_dual_CD(n:ℕ)(s:ℝ):
    CDdual n s=15*(n:ℝ)^2/π^4+20*colorCas n/(π^2*exp s):=by
  unfold CDdual;rw [dual_second];unfold central response2
  rw [dual_exp];field_simp [pi_ne_zero,exp_ne_zero];ring
theorem exact_dual_b2(n:ℕ)(s:ℝ):b2dual n s=2*(n:ℝ)^2+8*π^2*colorCas n/(3*exp s):=by
  unfold b2dual;rw [dual_second];unfold central response2;rw [dual_exp];ring
theorem exact_dual_b1(n:ℕ)(s:ℝ):b1dual n s=4*(n:ℝ)^2/3+8*π^2*colorCas n/(3*exp s):=by
  unfold b1dual central;rw [exact_dual_b2];ring
theorem dual_saturation(n:ℕ)(s:ℝ):iteratedDeriv 2 (dualF n) s+|deriv (dualF n) s|=central n:=by
  rw [dual_second,dual_derivative,abs_of_nonneg]
  · unfold response1 response2;ring
  · unfold response1 central
    linarith [mul_nonneg (exp_pos (dualS s)).le (colorCas_nonneg n),sq_nonneg (n:ℝ)]

/-- Independent true rank-jump collective scalar normalization,
specialized to the one-sided leading residue k=N. The constant
term is Waddell's Ward prediction, not a one-loop rank-jump proof. -/
theorem direct_weak_subtraction(n:ℕ)(s:ℝ):
    CDdual n s-40*(AdS5CFT4.SUSY.RankWeakDisplacement.weakK n (exp s))/π^2=15*(n:ℝ)^2/π^4:=by
  rw [exact_dual_CD]
  unfold AdS5CFT4.SUSY.RankWeakDisplacement.weakK AdS5CFT4.SUSY.RankWeakDisplacement.color colorCas
  ring
theorem direct_weak_flux(n:ℕ)(s:ℝ):
    Tendsto (AdS5CFT4.SUSY.RankGraphNormal.separatedFlux (AdS5CFT4.SUSY.RankWeakDisplacement.weakK n (exp s)) 1)
      (𝓝[>] (0:ℝ)) (𝓝 (CDdual n s-15*(n:ℝ)^2/π^4)):=by
  have H:=AdS5CFT4.SUSY.RankGraphNormal.separated_displacement (AdS5CFT4.SUSY.RankWeakDisplacement.weakK n (exp s)) (show (0:ℝ)<1 by norm_num)
  have E:=direct_weak_subtraction n s
  have F:40*(AdS5CFT4.SUSY.RankWeakDisplacement.weakK n (exp s))/(π^2*1^4)=CDdual n s-15*(n:ℝ)^2/π^4:=by norm_num;linarith [E]
  rw [←F];exact H
#print axioms exact_dual_CD
#print axioms exact_dual_b1
#print axioms dual_saturation
#print axioms direct_weak_flux
end AdS5CFT4.Localization.BoundaryNeumann
