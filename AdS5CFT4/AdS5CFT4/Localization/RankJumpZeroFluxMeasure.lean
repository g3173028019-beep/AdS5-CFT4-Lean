import AdS5CFT4.Localization.RankJumpZeroFluxEndpoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Exact finite cutoffs for the original half-circle Fourier
residual. After endpoint reflection the positive half-interval
becomes the actual scaled Laplace boundary layer. No assertion
of exponential suppression survives the integrated endpoint. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpZeroFlux
open Sommerfeld

theorem reflected_edge{L:ℝ}(H:0<L)(j:ℝ):
    L*(∫u in (0:ℝ)..π/2,cos (j*u)*fermi (L*sin u))=
      ∫t in Ioi 0,edge L j t:=by
  have S: (∫t in Ioi 0,edge L j t)=∫t in (0:ℝ)..L*π/2,edgeCore L j t:=by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have A:(∫t in Ioi 0,edge L j t)=∫t in Ioc 0 (L*π/2),edge L j t:=by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s:=Ioc (0:ℝ) (L*π/2)) (t:=Ioi (0:ℝ)) measurableSet_Ioi (fun _ T=>T.1)
      intro t T
      have P:¬t≤L*π/2:=fun Q=>T.2 ⟨T.1,Q⟩
      simp [edge,P]
    rw [A]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t T
    exact if_pos T.2
  rw [S]
  have B:=intervalIntegral.integral_comp_mul_left (edgeCore L j) H.ne' (a:=0) (b:=π/2)
  have Q:(fun u:ℝ=>edgeCore L j (L*u))=(fun u=>cos (j*u)*fermi (L*sin u)):=by
    funext u
    unfold edgeCore
    rw [show j*(L*u)/L=j*u by field_simp <;>ring,show L*u/L=u by field_simp]
  rw [Q,mul_zero,show L*(π/2)=L*π/2 by ring,smul_eq_mul] at B
  rw [B]
  field_simp [H.ne']

/-- The exact positive half of the residual Fourier integral in
    the source, with L=4πg and even charge 2m. -/
def halfResidual(L:ℝ)(m:ℕ):ℝ:=
  ∫θ in (0:ℝ)..π/2,cos (2*(m:ℝ)*θ)*fermi (L*cos θ)

theorem half_reflection(L:ℝ)(m:ℕ):
    halfResidual L m=(-1:ℝ)^m*(∫u in (0:ℝ)..π/2,cos (2*(m:ℝ)*u)*fermi (L*sin u)):=by
  unfold halfResidual
  have H:=intervalIntegral.integral_comp_sub_left
    (f:=fun θ:ℝ=>cos (2*(m:ℝ)*θ)*fermi (L*cos θ)) (a:=0) (b:=π/2) (π/2)
  simp only [sub_self,sub_zero] at H
  rw [←H]
  have Q(u:ℝ):cos (2*(m:ℝ)*(π/2-u))*fermi (L*cos (π/2-u))=
      (-1:ℝ)^m*(cos (2*(m:ℝ)*u)*fermi (L*sin u)):=by
    rw [show 2*(m:ℝ)*(π/2-u)=m*π-2*(m:ℝ)*u by ring,cos_nat_mul_pi_sub,cos_pi_div_two_sub]
    ring
  simp_rw [Q]
  rw [intervalIntegral.integral_const_mul]

theorem residual_limit(m:ℕ):
    Tendsto (fun L:ℝ=>L*halfResidual L m) atTop (𝓝 ((-1:ℝ)^m*π^2/12)):=by
  have X:=(actual_edge_limit (2*(m:ℝ))).const_mul ((-1:ℝ)^m)
  have E:(-1:ℝ)^m*(π^2/12)=(-1:ℝ)^m*π^2/12:=by ring
  rw [E] at X
  apply X.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
  rw [half_reflection,←reflected_edge H (2*(m:ℝ))]
  ring

theorem residual_nonexponential(m:ℕ):
    Tendsto (fun L:ℝ=>L*|halfResidual L m|) atTop (𝓝 (π^2/12)):=by
  have H:=(residual_limit m).abs
  have E:|(-1:ℝ)^m*π^2/12|=π^2/12:=by
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (sq_nonneg _)]
    norm_num
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L P
  rw [abs_mul,abs_of_pos P]

#print axioms reflected_edge
#print axioms residual_limit
#print axioms residual_nonexponential
end AdS5CFT4.Localization.RankJumpZeroFlux
