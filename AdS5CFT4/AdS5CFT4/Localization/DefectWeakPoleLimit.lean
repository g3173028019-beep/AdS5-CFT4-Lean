import AdS5CFT4.Localization.DefectWeakPoleCoeffs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! Actual positive-dimension family and true normalized long pole.
For *fixed* 0<χ<1, control the complete Gauss tail uniformly near Δ=1.
No interchange between weak-coupling and χ→0 of the physical OPE
sum is inferred. -/
noncomputable section
open Real Complex Filter
open scoped Topology ENNReal
namespace AdS5CFT4.Localization.DefectWeak
open AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.DefectLine.SignAudit
def term(d x:ℝ)(n:ℕ):ℂ:=(x:ℂ)^n*(rCoeff d n:ℂ)
def maj(x:ℝ)(n:ℕ):ℝ:=((n+1:ℝ)*(n+2)/2)*x^n

theorem maj_summable{x:ℝ}(X:0<x)(H:x<1):Summable (maj x):=by
  have K:‖x‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos X] using H
  have A:=summable_pow_mul_geometric_of_norm_lt_one 2 K
  have B:=summable_pow_mul_geometric_of_norm_lt_one 1 K
  have C:=summable_geometric_of_norm_lt_one K
  apply (((A.mul_left (1/2:ℝ)).add (B.mul_left (3/2:ℝ))).add C).congr
  intro n;unfold maj
  simp only [pow_one];ring

theorem term_bound{d x:ℝ}(D:1≤d)(E:d≤2)(X:0<x)(n:ℕ):‖term d x n‖≤maj x n:=by
  unfold term maj
  rw [norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos X,abs_of_pos (coeff_pos D n)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (coeff_bound D E n) (pow_nonneg X.le _)
theorem true_sum{d x:ℝ}(D:1≤d)(X:0<x)(H:x<1):
    (∑'n:ℕ,term d x n)=(gp d).sum (x:ℂ):=by
  have K:‖(x:ℂ)‖ₑ<1:=AdS5CFT4.SUSY.DefectLine.SignAudit.real_disk ⟨X,H⟩
  have S:=powers (gp d) (K.trans_le (gp_radius d D))
  simp_rw [coeff_exact d D] at S
  exact S.tsum_eq

theorem actual_gauss_limit{x:ℝ}(X:0<x)(H:x<1):
    Tendsto (fun d:ℝ↦(gp d).sum (x:ℂ)) (𝓝[>]1) (𝓝 ((gp 1).sum (x:ℂ))):=by
  have B:∀ n:ℕ,Tendsto (fun d:ℝ↦term d x n) (𝓝[>]1) (𝓝 (term 1 x n)):=by
    intro n
    have F:=Complex.continuous_ofReal.continuousAt.comp (coeff_cont n)
    have J:ContinuousAt (fun _ : ℝ↦(x:ℂ)^n) 1:=continuousAt_const
    have C:ContinuousAt (fun d:ℝ↦term d x n) 1:=J.mul F
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  have M:∀ᶠ d in 𝓝[>] (1:ℝ),∀n,‖term d x n‖≤maj x n:=by
    filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with d D n
    exact term_bound D.1.le D.2.le X n
  have T:=tendsto_tsum_of_dominated_convergence (maj_summable X H) B M
  rw [true_sum (by norm_num: (1:ℝ)≤1) X H] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with d D
  exact true_sum D.le X H

def realLong(d x:ℝ):ℝ:=x^(d+1)/(1-d)*((gp d).sum (x:ℂ)).re
def regularized(d x:ℝ):ℝ:=(d-1)*realLong d x

theorem pole_exact{d x:ℝ}(D:1<d):regularized d x= -x^(d+1)*((gp d).sum (x:ℂ)).re:=by
  unfold regularized realLong
  field_simp [sub_ne_zero.mpr D.ne]
  ring

theorem true_unit_residue{x:ℝ}(X:0<x)(H:x<1):
    Tendsto (fun d:ℝ↦regularized d x) (𝓝[>]1) (𝓝 (unitResidue x)):=by
  have A:Continuous (fun d:ℝ↦x^(d+1)):= (continuous_const_rpow X.ne').comp (continuous_id.add continuous_const)
  have B:=A.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ)≤𝓝 1)
  have C:=Complex.continuous_re.continuousAt.tendsto.comp (actual_gauss_limit X H)
  have T:=B.neg.mul C
  have E:(-x^((1:ℝ)+1))*((gp 1).sum (x:ℂ)).re=unitResidue x:=by
    unfold unitResidue uH up gp
    norm_num [Real.rpow_natCast]
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with d D
  exact (pole_exact D).symm
#print axioms actual_gauss_limit
#print axioms true_unit_residue
end AdS5CFT4.Localization.DefectWeak
