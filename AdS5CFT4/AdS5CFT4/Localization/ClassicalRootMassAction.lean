import AdS5CFT4.Localization.ClassicalRootMassRoots
import AdS5CFT4.Localization.MassHessian
/-! # Physical one-loop Barnes determinant on B/C/D Cartan
The exponents include rank-N neutral weights and each of the two
signs of every positive root. We use the same true log Barnes kernel
as SU(N), but not the SU(N) gap list or unit Gaussian weight. -/
open Real Filter Set Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassKernel MassRadius MassLinear
def L {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N)(m:ℝ):ℝ:=
  -(N:ℝ)*ell m+∑r∈roots N k,
    (2*ell (s*rootVal k x r)-ell (s*rootVal k x r+m)-ell (s*rootVal k x r-m))
def L1 {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N)(m:ℝ):ℝ:=
  -(N:ℝ)*MassKernel.slope m+∑r∈roots N k,(-MassKernel.slope (s*rootVal k x r+m)+MassKernel.slope (s*rootVal k x r-m))
def L2 {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N)(m:ℝ):ℝ:=
  (N:ℝ)*kernel m+∑r∈roots N k,(kernel (s*rootVal k x r+m)+kernel (s*rootVal k x r-m))
def insert {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N):ℝ:=
  ∑r∈roots N k,2*kernel (s*rootVal k x r)
theorem first {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N)(m:ℝ):
  HasDerivAt (L k s x) (L1 k s x m) m:=by
  have P (r:Root N):HasDerivAt (fun z↦ell (s*rootVal k x r+z)) (MassKernel.slope (s*rootVal k x r+m)) m:=by
    simpa [Function.comp_def] using (ell_deriv (s*rootVal k x r+m)).comp m ((hasDerivAt_id' m).const_add _)
  have Q (r:Root N):HasDerivAt (fun z↦ell (s*rootVal k x r-z)) (-MassKernel.slope (s*rootVal k x r-m)) m:=by
    simpa [Function.comp_def,mul_neg] using (ell_deriv (s*rootVal k x r-m)).comp m ((hasDerivAt_id' m).const_sub _)
  have D (r:Root N):HasDerivAt
    (fun z↦2*ell (s*rootVal k x r)-ell (s*rootVal k x r+z)-ell (s*rootVal k x r-z))
    (-MassKernel.slope (s*rootVal k x r+m)+MassKernel.slope (s*rootVal k x r-m)) m:=by
    simpa only [neg_neg,sub_eq_add_neg] using ((P r).const_sub _).fun_sub (Q r)
  exact ((ell_deriv m).const_mul (-(N:ℝ))).fun_add (HasDerivAt.fun_sum (u:=roots N k) (fun r _↦D r))
theorem second {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N)(m:ℝ):
  HasDerivAt (L1 k s x) (L2 k s x m) m:=by
  have P (r:Root N):HasDerivAt (fun z↦MassKernel.slope (s*rootVal k x r+z)) (-kernel (s*rootVal k x r+m)) m:=by
    simpa [Function.comp_def] using (slope_deriv (s*rootVal k x r+m)).comp m ((hasDerivAt_id' m).const_add _)
  have Q (r:Root N):HasDerivAt (fun z↦MassKernel.slope (s*rootVal k x r-z)) (kernel (s*rootVal k x r-m)) m:=by
    simpa [Function.comp_def,mul_neg] using (slope_deriv (s*rootVal k x r-m)).comp m ((hasDerivAt_id' m).const_sub _)
  have D (r:Root N):HasDerivAt
    (fun z↦-MassKernel.slope (s*rootVal k x r+z)+MassKernel.slope (s*rootVal k x r-z))
    (kernel (s*rootVal k x r+m)+kernel (s*rootVal k x r-m)) m:=by
    simpa only [neg_neg,Pi.neg_apply] using (P r).neg.fun_add (Q r)
  apply (((slope_deriv m).const_mul (-(N:ℝ))).fun_add (HasDerivAt.fun_sum (u:=roots N k) (fun r _↦D r))).congr_deriv
  unfold L2
  ring
@[simp] theorem L_zero {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N):L k s x 0=0:=by
  simp only [L,ell_zero,mul_zero,add_zero,sub_zero,zero_add]
  apply sum_eq_zero;intro r _;ring
@[simp] theorem L1_zero {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N):L1 k s x 0=0:=by simp [L1]
@[simp] theorem L2_zero {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N):L2 k s x 0=insert k s x:=by
  simp only [L2,insert,kernel_zero,mul_zero,zero_add,add_zero,sub_zero,two_mul]
theorem measurableL {N:ℕ}(k:ℕ)(s m:ℝ):Measurable (fun x:cartan N↦L k s x m):=by
  have h(r:Root N):Measurable (fun x:cartan N↦rootVal k x r):=(root_continuous k r).measurable
  unfold L
  fun_prop
theorem measurableL1 {N:ℕ}(k:ℕ)(s m:ℝ):Measurable (fun x:cartan N↦L1 k s x m):=by
  have h(r:Root N):Measurable (fun x:cartan N↦rootVal k x r):=(root_continuous k r).measurable
  unfold L1
  fun_prop
theorem measurableL2 {N:ℕ}(k:ℕ)(s m:ℝ):Measurable (fun x:cartan N↦L2 k s x m):=by
  have h(r:Root N):Measurable (fun x:cartan N↦rootVal k x r):=(root_continuous k r).measurable
  unfold L2
  fun_prop
#print axioms second
end AdS5CFT4.Localization.ClassicalRootMass
