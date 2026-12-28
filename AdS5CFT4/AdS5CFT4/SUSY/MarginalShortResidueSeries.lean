import AdS5CFT4.SUSY.MarginalShortResidueMajor
import Mathlib.Analysis.Normed.Group.Tannery
/-! Actual complex 2F1 parameter limits at the shortening wall.
Use genuine positive Pochhammer majorants uniformly on g∈(0,1],
then Tannery dominated convergence on the entire regular disk.
No formal termwise residue or unknown analytic-continuation
normalization is invoked. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Filter Set Blocks MarginalDescendant
open scoped Topology

abbrev rightZero:=𝓝[>] (0:ℝ)
lemma wall_interval_eventually:∀ᶠg:ℝ in rightZero,0<g∧g≤1:=by
 have U:∀ᶠ g:ℝ in 𝓝 (0:ℝ),g<1:=Iio_mem_nhds (by norm_num)
 have J:∀ᶠ g:ℝ in rightZero,0<g:=self_mem_nhdsWithin
 filter_upwards [J,U.filter_mono nhdsWithin_le_nhds] with g hg hg'
 exact ⟨hg,hg'.le⟩
def lowResidueSum(g s:ℝ)(z:ℂ):ℂ:=∑'n:ℕ,(lowResidue g s n:ℂ)*z^n

theorem actual_lowResidueSum_limit(s:ℝ){z:ℂ}(hz:‖z‖<1):
 Tendsto (fun g:ℝ=>lowResidueSum g s z) rightZero
  (𝓝 ((s^2:ℝ)* (gauss (1+(s:ℂ)) (1+(s:ℂ)) 2).sum z)):=by
 have S:=actual_mixedGauss_real_summable (h:=1) (by norm_num) (|s|+1)
       (norm_nonneg z) hz
 have M:Summable (fun n=>(|s|+1)^2*coeff 1 (|s|+1) n*‖z‖^n):=by
   simpa only [mul_assoc] using S.mul_left ((|s|+1)^2)
 have C (n:ℕ):Tendsto (fun g:ℝ=>(lowResidue g s n:ℂ)*z^n) rightZero
     (𝓝 ((s^2*coeff 1 s n:ℝ)*z^n)):=
   (Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_lowResidue_limit s n)).mul_const _
 have H:=tendsto_tsum_of_dominated_convergence M C (by
   filter_upwards [wall_interval_eventually] with g hg n
   rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (lowResidue_nonneg hg.1.le s n),norm_pow]
   exact mul_le_mul_of_nonneg_right (lowResidue_major hg.1.le hg.2 s n) (pow_nonneg (norm_nonneg z) n))
 have A:=actual_mixedGauss_sum (h:=1) (by norm_num) s hz
 have E:(∑'n:ℕ,(s^2*coeff 1 s n:ℝ)*z^n)=
      (s^2:ℝ)*(gauss (1+(s:ℂ)) (1+(s:ℂ)) 2).sum z:=by
   simp only [Complex.ofReal_mul,mul_assoc,tsum_mul_left]
   congr 1
   simpa only [Complex.ofReal_add,Complex.ofReal_one,mul_one] using A.tsum_eq
 rw [E] at H
 exact H

theorem actual_scaled_low_gauss{g:ℝ}(hg:0<g)(s:ℝ){z:ℂ}(hz:‖z‖<1):
 ((2*g:ℝ):ℂ)*(gauss (g+s:ℝ) (g+s:ℝ) (2*(g:ℂ))).sum z=
 ((2*g:ℝ):ℂ)+z*lowResidueSum g s z:=by
 have G:=actual_mixedGauss_sum hg s hz
 have H:=G.summable.mul_left ((2*g:ℝ):ℂ)
 rw [←G.tsum_eq,←tsum_mul_left,H.tsum_eq_zero_add]
 simp only [coeff_zero,Complex.ofReal_one,pow_zero,mul_one]
 congr 1
 unfold lowResidueSum
 rw [←tsum_mul_left]
 apply tsum_congr;intro n
 rw [pow_succ,←mul_assoc,←Complex.ofReal_mul,actual_lowResidue_coeff hg s n]
 ring

#print axioms actual_lowResidueSum_limit
#print axioms actual_scaled_low_gauss
end AdS5CFT4.SUSY.MarginalSpin
