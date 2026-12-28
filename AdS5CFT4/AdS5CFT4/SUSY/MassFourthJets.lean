import AdS5CFT4.Localization.MassCurvature
import AdS5CFT4.Localization.MassIntegrated

/-! # Differentiating the finite-rank round-sphere integrand four times
The higher insertions are the derivatives of the original Barnes measure.
Pair antisymmetry kills the cubic at zero mass. Its global derivative
bound then gives a mass-neighborhood estimate independent of eigenvalues. -/
open Real Set Filter Finset MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SphereFourth
open Localization Localization.MassKernel Localization.MassAction Localization.MassCurvature Localization.MassEnvelope Localization.MassHessian

def L3 {N}(s:ℝ)(x:cartan N)(m:ℝ):= -K1 m+∑ i,∑j,K1 (gap s x i j+m)
def L4 {N}(s:ℝ)(x:cartan N)(m:ℝ):= -K2 m+∑ i,∑j,K2 (gap s x i j+m)
def F3 {N}(s m:ℝ)(x:cartan N):=F s m x*(L1 s x m^3+3*L1 s x m*L2 s x m+L3 s x m)
def F4 {N}(s m:ℝ)(x:cartan N):=F s m x*(L1 s x m^4+6*L1 s x m^2*L2 s x m+3*L2 s x m^2+
      4*L1 s x m*L3 s x m+L4 s x m)
def bound (N:ℕ):=36*(1+(N:ℝ)^2)*moment 3

theorem dL2 {N}(s:ℝ)(x:cartan N)(m:ℝ) : HasDerivAt (L2 s x) (L3 s x m) m := by
  have H (i j:Fin N):=(dK (gap s x i j+m)).comp m ((hasDerivAt_id' m).const_add (gap s x i j))
  unfold L2 L3
  simpa [Function.comp_def] using
    (dK m).neg.fun_add (HasDerivAt.fun_sum (u:=univ) fun i _↦HasDerivAt.fun_sum (u:=univ) fun j _↦H i j)
theorem dL3 {N}(s:ℝ)(x:cartan N)(m:ℝ) : HasDerivAt (L3 s x) (L4 s x m) m := by
  have H (i j:Fin N):=(dK1 (gap s x i j+m)).comp m ((hasDerivAt_id' m).const_add (gap s x i j))
  unfold L3 L4
  simpa [Function.comp_def] using
    (dK1 m).neg.fun_add (HasDerivAt.fun_sum (u:=univ) fun i _↦HasDerivAt.fun_sum (u:=univ) fun j _↦H i j)

theorem dF2 {N}(s:ℝ)(x:cartan N)(m:ℝ):HasDerivAt (fun t↦F2 s t x) (F3 s m x) m := by
  apply ((d0 s x m).fun_mul (((second s x m).pow 2).fun_add (dL2 s x m))).congr_deriv
  unfold F1 F3;simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];ring
theorem dF3 {N}(s:ℝ)(x:cartan N)(m:ℝ):HasDerivAt (fun t↦F3 s t x) (F4 s m x) m := by
  have A:=second s x m;have B:=dL2 s x m
  apply ((d0 s x m).fun_mul (((A.pow 3).fun_add ((A.const_mul 3).fun_mul B)).fun_add (dL3 s x m))).congr_deriv
  unfold F1 F4;simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];ring

theorem oddK1 (x:ℝ):K1 (-x)= -K1 x := by
  unfold K1;rw [←tsum_neg];apply tsum_congr;intro j;unfold b1;ring

@[simp] theorem cubic_zero {N}(s:ℝ)(x:cartan N):L3 s x 0=0 := by
  have Z:=oddK1 0;rw [neg_zero] at Z
  have O (i j:Fin N):K1 (gap s x j i)= -K1 (gap s x i j):=by rw [←oddK1];congr 1;unfold gap;ring
  have H:(∑i,∑j,K1 (gap s x i j))= -(∑i,∑j,K1 (gap s x i j)):=by
    calc _=∑j,∑i,K1 (gap s x i j):=sum_comm
         _=_:=by rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;rw [←sum_neg_distrib];exact sum_congr rfl (fun j _↦O i j)
  simp only [L3,add_zero];linarith

theorem bound_nn (N:ℕ):0≤bound N:=by unfold bound;have :=moment_nn 3;positivity
theorem four_bound {N}(s:ℝ)(x:cartan N)(m:ℝ):|L4 s x m|≤bound N := by
  have B (i:Fin N): |∑j,K2 (gap s x i j+m)|≤∑_j:Fin N,36*moment 3:=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _↦(global _).2))
  have Q:=((Finset.abs_sum_le_sum_abs (fun i:Fin N↦∑j,K2 (gap s x i j+m)) univ).trans (sum_le_sum fun i _↦B i))
  have W:=add_le_add (global m).2 Q
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at W
  exact (abs_add_le _ _).trans (by rw [abs_neg];unfold bound;linarith only [W])

theorem three_bound {N}(s:ℝ)(x:cartan N){m:ℝ}(hm:m∈Icc (-1:ℝ) 1):|L3 s x m|≤bound N := by
  have H:=(convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _↦(dL3 s x z).hasDerivWithinAt) (fun z _↦by simpa only [norm_eq_abs] using four_bound s x z)
    (show (0:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num) hm
  rw [cubic_zero,sub_zero,sub_zero,norm_eq_abs,norm_eq_abs] at H
  exact H.trans (by simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hm) (bound_nn N))

#print axioms dF3
#print axioms three_bound
end AdS5CFT4.SUSY.SphereFourth
