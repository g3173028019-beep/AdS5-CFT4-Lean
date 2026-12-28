import AdS5CFT4.SUSY.BackToBackGammaJets
import AdS5CFT4.SUSY.ColliderEulerMoment

/-! # Real Euler–Gamma jet to quadratic order with a uniform remainder

Reuse the checked GammaSeq logarithm and harmonic normalization, and
the genuine Basel and positive cubed moment sums. Each absolutely
summable row has an explicit cubic log remainder. This controls the
finite part of the 1/a² inclusive real and virtual rates without
assuming a formal Laurent series.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InclusiveBPS
open Real Set Filter Finset
open scoped Topology
open AdS5CFT4.Localization.VirasoroEuler (p log_seq small)
open AdS5CFT4.Localization.IIBR4Constant (zeta)
open AdS5CFT4.Localization.VirasoroLowEnergy (spectrum)
open AdS5CFT4.SUSY.RecoilGamma (harmonicBand harmonic_eq)
open AdS5CFT4.SUSY.ColliderString (msum mp p_ge)

def logReg (a : ℝ) := log (Gamma (1+a))+eulerMascheroniConstant*a
def gammaRow (a : ℝ) (j : ℕ) := a/p j-log (1+a/p j)

theorem harmonic_limit : Tendsto (fun N:ℕ=>harmonicBand N-log N) atTop
    (𝓝 eulerMascheroniConstant) := by
  have T:=Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have C:= (Real.tendsto_log_comp_add_sub_log 1).comp tendsto_natCast_atTop_atTop
  have V:=T.add C
  convert V using 1
  · ext N
    simp [harmonic_eq] <;> ring
  · simp

theorem gamma_row_log {a : ℝ} (ha : |a|≤1/2) (j : ℕ) :
    log (1+a/p j)=log (1+a+j)-log (1+(j:ℝ)) := by
  have P : 0<p j := by unfold p;positivity
  have A : 0<1+a+j := add_pos_of_pos_of_nonneg (small ha).2 (Nat.cast_nonneg _)
  have E : 1+a/p j=(1+a+j)/p j := by unfold p;field_simp;ring
  rw [E,log_div A.ne' P.ne']
  congr 1
  unfold p
  ring

theorem row_euler {a : ℝ} (ha : |a|≤1/2) :
    Tendsto (fun N:ℕ=>∑ j∈range (N+1),gammaRow a j) atTop (𝓝 (logReg a)) := by
  have A:= ((GammaSeq_tendsto_Gamma (1+a)).log (Gamma_pos_of_pos (small ha).2).ne').sub
    ((GammaSeq_tendsto_Gamma 1).log (Gamma_pos_of_pos one_pos).ne')
  have B := A.add (harmonic_limit.const_mul a)
  have E : log (Gamma (1+a))-log (Gamma 1)+a*eulerMascheroniConstant=logReg a := by
    simp [logReg,Gamma_one] <;> ring
  rw [E] at B
  apply B.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N H
  change log (GammaSeq (1+a) N)-log (GammaSeq 1 N)+a*(harmonicBand N-log N)=_
  simp only [gammaRow,sum_sub_distrib,gamma_row_log ha,log_seq (small ha).2 H,
    log_seq zero_lt_one H]
  simp_rw [div_eq_mul_inv]
  rw [←mul_sum]
  simp [harmonicBand,div_eq_mul_inv]
  ring

theorem local_log_row {q : ℝ} (h : |q|≤1/2) :
    |q-log (1+q)-q^2/2|≤2*|q|^3 := by
  have T:=Real.abs_log_sub_add_sum_range_le (x := -q) (by rw [abs_neg];linarith) 2
  norm_num [Finset.sum_range_succ,abs_neg] at T
  have E : q-log (1+q)-q^2/2 = -((-q)+q^2/2+log (1+q)) := by ring
  rw [E,abs_neg]
  have U : |q|^3/(1-|q|)≤2*|q|^3 := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (abs_nonneg q) (sq_nonneg (|q|)), mul_nonneg
      (pow_nonneg (abs_nonneg q) 3) (sub_nonneg.mpr h)]
  apply le_trans _ U
  convert T using 1 <;> ring

theorem gamma_row_bound {a : ℝ} (h : |a|≤1/2) (j : ℕ) :
    |gammaRow a j-a^2/2*(1/(p j)^2)| ≤ 2*|a|^3*(1/(p j)^3) := by
  have P : 0<p j:=by unfold p;positivity
  have H : |a/p j|≤1/2 := by
    rw [abs_div,abs_of_pos P]
    exact (div_le_iff₀ P).mpr (h.trans (by linarith [p_ge j]))
  have T:=local_log_row H
  unfold gammaRow
  rw [show a^2/2*(1/(p j)^2)=(a/p j)^2/2 by field_simp <;>ring]
  rw [abs_div,abs_of_pos P,div_pow] at T
  convert T using 1 <;> field_simp <;>ring

theorem log_gamma_quadratic {a : ℝ} (h : |a|≤1/2) :
    |logReg a-(π^2/12)*a^2|≤2*|a|^3*zeta 3 := by
  have A:=row_euler h
  have U:= (msum.mul_left (a^2/2)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have V:=((spectrum (k:=3) (by decide)).mul_left (2*|a|^3)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have T:=le_of_tendsto_of_tendsto' (A.sub U).abs V (fun N=>by
    change |(∑j∈range (N+1),gammaRow a j)-(∑ j∈range (N+1),a^2/2*(1/(p j)^2))|≤_
    rw [←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _=>gamma_row_bound h j)))
  convert T using 1
  congr 1
  ring

#print axioms row_euler
#print axioms log_gamma_quadratic
end AdS5CFT4.Perturbative.InclusiveBPS
