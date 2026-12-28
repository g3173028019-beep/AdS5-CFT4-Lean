import AdS5CFT4.SUSY.MarginalShortHighSeries
import AdS5CFT4.SUSY.DolanOsborn
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! Actual unequal-external ordinary 4d DO block residue at
the symmetric-traceless shortening wall. The long dimension
Δ=ℓ+2+2g has a null-divergence would-be primary of spin ℓ−1,
dimension ℓ+3. The precise s² residue follows from the true
Gauss limit, not from postulated recombination coefficients. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Filter Set Blocks
open scoped Topology

lemma cpow_real_param_limit(z:ℂ)(hz:z≠0)(h0:ℝ):
 Tendsto (fun g:ℝ=>z^((h0+g:ℝ):ℂ)) rightZero (𝓝 (z^(h0:ℂ))) :=by
 have A:ContinuousAt (fun g:ℝ=>z^((h0+g:ℝ):ℂ)) 0:=
   (continuous_const_cpow' hz).continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id))
 simpa using A.tendsto.mono_left nhdsWithin_le_nhds

theorem actual_scaled_low_seed(s:ℝ){z:ℂ}(hz0:z≠0)(hz:‖z‖<1):
 Tendsto (fun g:ℝ=>((2*g:ℝ):ℂ)*seed s s g z) rightZero
    (𝓝 ((s^2:ℝ)*seed s s 1 z)):=by
 have P:Tendsto (fun g:ℝ=>z^(g:ℂ)) rightZero (𝓝 (1:ℂ)):=by
   simpa using cpow_real_param_limit z hz0 0
 have H:Tendsto (fun g:ℝ=>((2*g:ℝ):ℂ)) rightZero (𝓝 (0:ℂ)):=by
   have F:ContinuousAt (fun g:ℝ=>((2*g:ℝ):ℂ)) 0:=by fun_prop
   simpa using F.tendsto.mono_left nhdsWithin_le_nhds
 have L: Tendsto (fun g:ℝ=>z^((g:ℝ):ℂ)*(((2*g:ℝ):ℂ)+z*lowResidueSum g s z))
   rightZero (𝓝 ((s^2:ℝ)*seed s s 1 z)):=by
   have J:=P.mul (H.add ((actual_lowResidueSum_limit s hz).const_mul z))
   unfold seed
   simp only [Complex.cpow_one,one_mul,zero_add] at J ⊢
   simpa [mul_comm,mul_left_comm,mul_assoc] using J
 apply L.congr'
 filter_upwards [wall_interval_eventually] with g hg
 unfold seed
 rw [show ((2*g:ℝ):ℂ)*(z^(g:ℂ)*(gauss ((g:ℂ)+(s:ℂ)) ((g:ℂ)+(s:ℂ)) (2*(g:ℂ))).sum z)=
  z^(g:ℂ)*(((2*g:ℝ):ℂ)*(gauss ((g+s:ℝ):ℂ) ((g+s:ℝ):ℂ) (2*(g:ℂ))).sum z) by
   rw [Complex.ofReal_add];ring,actual_scaled_low_gauss hg.1 s hz]
theorem actual_high_seed_limit{h0:ℝ}(hh:0<h0)(s:ℝ){z:ℂ}(hz0:z≠0)(hz:‖z‖<1):
 Tendsto (fun g:ℝ=>seed s s ((h0+g:ℝ):ℂ) z) rightZero (𝓝 (seed s s h0 z)):=by
 have H:=(cpow_real_param_limit z hz0 h0).mul (actual_highGauss_limit hh s hz)
 simpa only [seed,Complex.ofReal_add] using H

def longWallDim(l:ℕ)(g:ℝ):ℝ:=(l:ℝ)+2+2*g
def nullWallDim(l:ℕ):ℝ:=(l:ℝ)+3
lemma long_high(l:ℕ)(g:ℝ):high (longWallDim l g:ℂ) l=(((l:ℝ)+1+g:ℝ):ℂ):=by
 unfold longWallDim high;push_cast;ring
lemma long_low(l:ℕ)(g:ℝ):low (longWallDim l g:ℂ) l=(g:ℂ):=by
 unfold longWallDim low;push_cast;ring
lemma null_high{l:ℕ}(hl:0<l):high (nullWallDim l:ℂ) ((l-1:ℕ):ℂ)=(↑((l:ℝ)+1):ℂ):=by
 unfold nullWallDim high
 rw [Nat.cast_sub (by omega:1≤l)]
 push_cast;ring
lemma null_low{l:ℕ}(hl:0<l):low (nullWallDim l:ℂ) ((l-1:ℕ):ℂ)=1:=by
 unfold nullWallDim low
 rw [Nat.cast_sub (by omega:1≤l)]
 push_cast;ring

theorem actual_unequal_DO_shortening_residue(l:ℕ)(hl:0<l)(s:ℝ){z y:ℂ}
    (Z0:z≠0)(Y0:y≠0)(Z:‖z‖<1)(Y:‖y‖<1):
 Tendsto (fun g:ℝ=>((2*g:ℝ):ℂ)*dolanOsborn s s (longWallDim l g) l z y)
    rightZero (𝓝 ((s^2:ℝ)*dolanOsborn s s (nullWallDim l) (l-1) z y)):=by
 have hp:0<(l:ℝ)+1:=by positivity
 have H1:=actual_high_seed_limit hp s Z0 Z
 have H2:=actual_high_seed_limit hp s Y0 Y
 have L1:=actual_scaled_low_seed s Z0 Z
 have L2:=actual_scaled_low_seed s Y0 Y
 have H:=((H1.mul L2).sub (L1.mul H2)).const_mul (pref z y)
 have E:((s^2:ℝ):ℂ)*dolanOsborn s s (nullWallDim l) (l-1) z y=
        pref z y*(seed s s (((l:ℝ)+1:ℝ):ℂ) z*((s^2:ℝ)*seed s s 1 y)-
          ((s^2:ℝ)*seed s s 1 z)*seed s s (((l:ℝ)+1:ℝ):ℂ) y):=by
   unfold dolanOsborn block alternating
   rw [null_high hl,null_low hl];ring
 rw [E]
 apply H.congr'
 filter_upwards with g
 unfold dolanOsborn block alternating
 rw [long_high,long_low]
 ring

#print axioms actual_scaled_low_seed
#print axioms actual_unequal_DO_shortening_residue
end AdS5CFT4.SUSY.MarginalSpin
