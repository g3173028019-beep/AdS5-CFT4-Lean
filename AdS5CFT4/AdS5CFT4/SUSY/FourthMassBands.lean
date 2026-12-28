import AdS5CFT4.SUSY.MassFourthAverage
import AdS5CFT4.SUSY.FourthMassTaylor
import Mathlib.Algebra.Order.Chebyshev

/-! # Uniform bands for the actual averaged fourth mass insertion
The connected fourth cumulant has a variance term. Its separate squared
insertion is controlled by a rank-dependent fourth Gaussian gap moment. -/
open Set MeasureTheory Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SphereFourth
open AdS5CFT4.Localization Localization.MassKernel Localization.MassCurvature Localization.MassAction
open Localization.MassHessian Localization.MassPairs Localization.MassEnvelope Localization.MassLinear

def contact (N:ℕ):=12*((N:ℝ)^2-1)*moment 3
def E₂ (s:ℝ):=120*s^2*moment 5
def E₄ (N:ℕ)(s:ℝ):=(420*moment 7+3*(6*moment 3)^2*(N:ℝ)^2)*s^4

theorem gap_band {N}(s:ℝ)(x:cartan N) :
    contact N-E₂ s*pair 2 x≤L4 s x 0 ∧
    L4 s x 0≤contact N-E₂ s*pair 2 x + 420*s^4*moment 7*pair 4 x := by
  let F:=fun i j:Fin N↦12*moment 3-120*s^2*moment 5*(x i-x j)^2
  let G:=fun i j:Fin N↦420*s^4*moment 7*(x i-x j)^4
  have S (i j:Fin N):F i j≤K2 (gap s x i j) ∧ K2 (gap s x i j)≤F i j+G i j := by
    have H:=fourth_band (gap s x i j);unfold gap at H;unfold F G gap
    constructor <;> linarith only [H.1,H.2]
  have lo:=sum_le_sum (s:=univ) (fun i _↦sum_le_sum (s:=univ) (fun j _↦(S i j).1))
  have hi:=sum_le_sum (s:=univ) (fun i _↦sum_le_sum (s:=univ) (fun j _↦(S i j).2))
  dsimp only [F,G] at lo hi
  simp only [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lo hi
  unfold L4 contact E₂ pair;simp only [K2_zero,add_zero];constructor <;> linarith only [lo,hi]

theorem pair_square {N}(x:cartan N): (pair 2 x)^2≤(N:ℝ)^2*pair 4 x := by
  let a:=fun i j:Fin N↦(x i-x j)^2
  have I:=sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i:Fin N↦∑j,a i j)
  have J:=sum_le_sum (s:=univ) (fun i (_:i∈Finset.univ)↦sq_sum_le_card_mul_sum_sq (s:=univ) (f:=a i))
  simp only [card_univ,Fintype.card_fin,←Finset.mul_sum] at I J
  have T:=mul_le_mul_of_nonneg_left J (Nat.cast_nonneg (α:=ℝ) N)
  unfold pair;dsimp only [a] at I T;simp only [←pow_mul] at T
  exact I.trans (by simpa only [sq (N:ℝ),mul_assoc] using T)

theorem insertion_sq {N}(s:ℝ)(x:cartan N):
    (insert s x)^2≤(6*moment 3)^2*(N:ℝ)^2*s^4*pair 4 x := by
  have H:0 ≤ MassAction.insert s x:=sum_nonneg (fun i _↦sum_nonneg (fun j _↦(bounds _).1))
  have B:=(Localization.MassPerturbation.point_bounds x s).2.1
  have E:=pow_le_pow_left₀ H B 2
  have J:=mul_le_mul_of_nonneg_left (pair_square x) (sq_nonneg (6*s^2*moment 3))
  exact E.trans (by linear_combination J)

theorem full_band {N}(s:ℝ)(x:cartan N):
    contact N-E₂ s*pair 2 x≤3*(insert s x)^2+L4 s x 0 ∧
    3*(insert s x)^2+L4 s x 0≤contact N-E₂ s*pair 2 x+E₄ N s*pair 4 x := by
  have H:=gap_band s x;have L:=insertion_sq s x
  unfold E₄;constructor <;> linarith only [H.1,H.2,L,sq_nonneg (insert s x)]

#print axioms full_band
end AdS5CFT4.SUSY.SphereFourth
