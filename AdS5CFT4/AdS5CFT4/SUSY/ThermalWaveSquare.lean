import AdS5CFT4.SUSY.ThermalNoPermanentDecay
import AdS5CFT4.SUSY.ThermalLehmannFrequencyRead
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual positive squared norm of the connected
thermal Wightman function is a two-transition Lehmann
sum, with frequency DIFFERENCES and product weights.
All products and infinite-sum sewing absolutely
converge with the same finite-reference hypothesis. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Complex Filter Set
open scoped Topology ComplexConjugate
variable {I:Type*}

def doubleWeight(w:I→ℝ)(p:I×I):ℝ:=w p.1*w p.2
def differenceFreq(ω:I→ℝ)(p:I×I):ℝ:=ω p.1-ω p.2

lemma doubleWeight_nonneg(w:I→ℝ)(P:∀i,0≤w i)(p:I×I):0≤doubleWeight w p:=
  mul_nonneg (P _) (P _)

lemma doubleWeight_summable(w:I→ℝ)(P:∀i,0≤w i)(S:Summable w):Summable (doubleWeight w):=
  S.mul_of_nonneg S P P

lemma oscillation_star(ω t:ℝ):star (oscillation ω t)=oscillation (-ω) t:=by
  unfold oscillation
  simp only [Complex.star_def,←Complex.exp_conj,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring_nf

lemma product_cell(w ω:I→ℝ)(i j:I)(t:ℝ):
    waveCell w ω i t*star (waveCell w ω j t)=waveCell (doubleWeight w) (differenceFreq ω) (i,j) t:=by
  unfold waveCell doubleWeight differenceFreq
  rw [star_mul,oscillation_star]
  -- The actual phase factors multiply at the difference frequency.
  have H:star (w j:ℂ)=(w j:ℂ):=by simp
  rw [H,sub_eq_add_neg,oscillation_add]
  push_cast
  ring

theorem actual_wave_squared(w ω:I→ℝ)(P:∀i,0≤w i)(S:Summable w)(t:ℝ):
    (Complex.normSq (waveSum w ω t):ℂ)=waveSum (doubleWeight w) (differenceFreq ω) t:=by
  have H:Summable (fun i=>‖waveCell w ω i t‖):=by simp_rw [waveCell_norm w ω P];exact S
  have J:Summable (fun i=>‖star (waveCell w ω i t)‖):=by simpa using H
  rw [←Complex.mul_conj]
  change waveSum w ω t*star (waveSum w ω t)=_
  unfold waveSum
  rw [tsum_star,tsum_mul_tsum_of_summable_norm H J]
  exact tsum_congr (fun p=>product_cell w ω p.1 p.2 t)

lemma plateauWeight_norm(d:Data)(p:Pair):‖plateauWeight d p‖≤midWeight d p:=by
  unfold plateauWeight
  split <;>simp [Complex.norm_real,Real.norm_of_nonneg (midWeight_nonneg d p),midWeight_nonneg d p]

theorem actual_connected_read(d:Data)(t:ℝ):
    midCorrelator d t-plateau d=waveSum (nonzeroTransition d) (gap d) t:=by
  unfold midCorrelator plateau waveSum
  have H:Summable (fun p=>‖midCell d p t‖):=by simp_rw [midCell_norm];exact actual_midWeight_summable d
  have J:Summable (fun p=>‖plateauWeight d p‖):=
    (actual_midWeight_summable d).of_nonneg_of_le (fun _=>norm_nonneg _) (plateauWeight_norm d)
  rw [←H.of_norm.tsum_sub J.of_norm]
  apply tsum_congr
  intro p
  by_cases K:gap d p=0 <;>simp [midCell,plateauWeight,waveCell,nonzeroTransition,K,oscillation]

theorem actual_connected_squared(d:Data)(t:ℝ):
    (Complex.normSq (midCorrelator d t-plateau d):ℂ)=
      waveSum (doubleWeight (nonzeroTransition d)) (differenceFreq (gap d)) t:=by
  rw [actual_connected_read]
  exact actual_wave_squared _ _ (nonzeroTransition_nonneg d) (nonzeroTransition_summable d) t

#print axioms actual_wave_squared
#print axioms actual_connected_read
#print axioms actual_connected_squared
end AdS5CFT4.SUSY.ThermalLehmann
