import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Literal traveling-mode coefficients in Metsaev–Tseytlin
hep-th/0202109v4 (2.9),(2.10),(2.47). In the common real
charge normalization where its zero mode squares to H,
the relative η vs θ normalizations of (2.30) leave
A=√(2ω)c_n and B=m/(√(2ω)c_n), with a harmless relative
i and Π acting on the second traveling species. Their squares
are exactly the light-cone H±P weights ω±k. -/
noncomputable section
namespace AdS5CFT4.SUSY.PPWaveDynamical
def wFreq(m k:ℝ):ℝ:=Real.sqrt (m^2+k^2)
def cNorm(m k:ℝ):ℝ:=1/Real.sqrt (1+((wFreq m k-k)/m)^2)
def leftAmp(m k:ℝ):ℝ:=Real.sqrt (2*wFreq m k)*cNorm m k
def rightAmp(m k:ℝ):ℝ:=m/leftAmp m k
lemma w_pos{m:ℝ}(hm:0<m)(k:ℝ):0<wFreq m k:=by
 apply Real.sqrt_pos.2
 positivity
lemma w_sq(m k:ℝ):wFreq m k^2=m^2+k^2:=Real.sq_sqrt (by positivity)
lemma w_gt_k{m:ℝ}(hm:0<m)(k:ℝ):k<wFreq m k:=by
 have E:=w_sq m k
 have P:=w_pos hm k
 nlinarith
lemma c_pos(m k:ℝ):0<cNorm m k:=by
 unfold cNorm;positivity
lemma left_pos{m:ℝ}(hm:0<m)(k:ℝ):0<leftAmp m k:=by
 unfold leftAmp;exact mul_pos (Real.sqrt_pos.2 (by have W:=w_pos hm k;positivity)) (c_pos _ _)
theorem leftAmp_sq{m:ℝ}(hm:0<m)(k:ℝ):leftAmp m k^2=wFreq m k+k:=by
 unfold leftAmp cNorm
 rw [mul_pow,Real.sq_sqrt (by have W:=w_pos hm k;positivity),div_pow,one_pow,
    Real.sq_sqrt (by positivity)]
 have H:wFreq m k^2=m^2+k^2:=w_sq _ _
 have D:1+((wFreq m k-k)/m)^2≠0:=by positivity
 rw [mul_one_div]
 apply (div_eq_iff D).2
 field_simp [hm.ne']
 linear_combination -(wFreq m k-k)*H
theorem rightAmp_sq{m:ℝ}(hm:0<m)(k:ℝ):rightAmp m k^2=wFreq m k-k:=by
 unfold rightAmp
 rw [div_pow,leftAmp_sq hm]
 have E:wFreq m k+k≠0:=by
  rw [←leftAmp_sq hm]
  exact pow_ne_zero 2 (left_pos hm k).ne'
 field_simp [E]
 nlinarith [w_sq m k]
#print axioms leftAmp_sq
#print axioms rightAmp_sq
end AdS5CFT4.SUSY.PPWaveDynamical
