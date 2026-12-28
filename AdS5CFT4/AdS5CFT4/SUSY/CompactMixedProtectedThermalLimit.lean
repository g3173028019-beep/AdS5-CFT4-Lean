import AdS5CFT4.SUSY.CompactMixedLengthThermalAnalytic
import AdS5CFT4.SUSY.CompactMixedKernelSpectralCount
import Mathlib.Analysis.Normed.Group.Tannery
/-! Positive anomalous-energy excitations decouple in the actual
length-weighted one-loop trace at large positive spectral weight.
The limit is exactly the measured physical harmonic-kernel
dimension trace, not an index or assumed protected character. -/
noncomputable section
open BigOperators Filter
open scoped Topology
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def protectedThermalLayer(N:ℕ)(β:ℝ)(l:ℕ):ℂ:=
  (protectedCount N l:ℂ)*Complex.exp (-((β*(l:ℝ):ℝ):ℂ))

lemma one_level_protected_limit{N:ℕ}(hN:0<N)(β:ℝ)(l:ℕ)(i:Fin (physicalDim N l)):
    Tendsto (fun t:ℝ=>Complex.exp (-((β*(l:ℝ):ℝ):ℂ)-(t:ℂ)*((actualLengthSpectrum N l).energy i:ℂ)))
      atTop (𝓝 (if (actualLengthSpectrum N l).energy i=0 then
        Complex.exp (-((β*(l:ℝ):ℝ):ℂ)) else 0)):=by
  let e:ℝ:=(actualLengthSpectrum N l).energy i
  change Tendsto (fun t:ℝ=>Complex.exp (-((β*(l:ℝ):ℝ):ℂ)-(t:ℂ)*(e:ℂ))) atTop
    (𝓝 (if e=0 then Complex.exp (-((β*(l:ℝ):ℝ):ℂ)) else 0))
  by_cases E:e=0
  · simpa [E] using (tendsto_const_nhds : Tendsto (fun _:ℝ=>Complex.exp (-((β*(l:ℝ):ℝ):ℂ))) atTop _)
  · rw [if_neg E]
    have P:0<e:=lt_of_le_of_ne (actual_spectral_linear_bounds hN l i).1 (Ne.symm E)
    have T:Tendsto (fun t:ℝ=>Real.exp ((-e)*t)) atTop (𝓝 0):=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr P))
    have U:=T.const_mul (Real.exp (-β*l))
    have V:=Complex.continuous_ofReal.continuousAt.tendsto.comp U
    convert V using 1
    · funext t
      simp only [Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_exp,←Complex.exp_add,
        Complex.ofReal_neg,Complex.ofReal_natCast]
      congr 1
      push_cast
      ring
    · simp

lemma protected_layer_sum(N:ℕ)(β:ℝ)(l:ℕ):
    (∑i:Fin (physicalDim N l),if (actualLengthSpectrum N l).energy i=0 then
      Complex.exp (-((β*(l:ℝ):ℝ):ℂ)) else 0)=protectedThermalLayer N β l:=by
  classical
  rw [←Finset.sum_filter]
  simp [protectedThermalLayer,protectedCount,Finset.sum_const,nsmul_eq_mul]

theorem actual_layer_protected_limit{N:ℕ}(hN:0<N)(β:ℝ)(l:ℕ):
    Tendsto (fun t:ℝ=>lengthThermalLayer N β l (t:ℂ)) atTop (𝓝 (protectedThermalLayer N β l)):=by
  rw [←protected_layer_sum]
  exact tendsto_finsetSum _ (fun i _=>one_level_protected_limit hN β l i)

def protectedThermal(N:ℕ)(β:ℝ):ℂ:=
  ∑'l:ℕ,(Module.finrank ℂ (LinearMap.ker (physicalH N l)):ℂ)*
    Complex.exp (-((β*(l:ℝ):ℝ):ℂ))

theorem actual_thermal_protected_limit{N:ℕ}(hN:0<N)(β:ℝ)(hβ:0<β):
    Tendsto (fun t:ℝ=>actualLengthThermal N β (t:ℂ)) atTop (𝓝 (protectedThermal N β)):=by
  have E:protectedThermal N β=∑'l:ℕ,protectedThermalLayer N β l:=by
    simp only [protectedThermal,protectedThermalLayer,actual_protected_count]
  rw [E]
  unfold actualLengthThermal
  apply tendsto_tsum_of_dominated_convergence (actual_length_major_summable N β hβ)
  · exact actual_layer_protected_limit hN β
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    intro l
    exact actual_layer_major hN β β le_rfl l (t:ℂ) (by
      change -(β-β)/lengthEnergyCap N<t
      simpa using ht)

#print axioms actual_layer_protected_limit
#print axioms actual_thermal_protected_limit
end AdS5CFT4.SUSY.CompactMixed
