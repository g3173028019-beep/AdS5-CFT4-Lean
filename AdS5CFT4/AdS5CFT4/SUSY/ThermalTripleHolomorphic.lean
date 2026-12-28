import AdS5CFT4.SUSY.ThermalTripleTubeBound
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
/-! Actual mixed complex-time derivative moments of the cyclic thermal
three-point series. The genuine hotter-reference norm controls both
independent frequencies, so each variable is holomorphic on the same
nonzero tube when the other is fixed in it. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open Real Complex Filter Set
open scoped Topology
open AdS5CFT4.SUSY.RadialSpectralInverse (momentBound energy_moment_bound)

def freq1(d:Data)(p:Triple):ℂ:=-I*(gap1 d p:ℂ)
def freq2(d:Data)(p:Triple):ℂ:=-I*(gap2 d p:ℂ)

def mixedCell(d:Data)(k l:ℕ)(p:Triple)(z w:ℂ):ℂ:=
  freq1 d p^k*freq2 d p^l*complexCell d p z w

def mixedMoment(d:Data)(k l:ℕ)(z w:ℂ):ℂ:=∑'p,mixedCell d k l p z w

def complexCorrelation(d:Data)(z w:ℂ):ℂ:=∑'p,complexCell d p z w

lemma mixed_zero(d:Data):mixedMoment d 0 0=complexCorrelation d:=by
  funext z w
  simp [mixedMoment,mixedCell,complexCorrelation]

lemma freq1_norm(d:Data)(p:Triple):‖freq1 d p‖=|gap1 d p|:=by
  simp [freq1,norm_mul,Complex.norm_real,Real.norm_eq_abs]
lemma freq2_norm(d:Data)(p:Triple):‖freq2 d p‖=|gap2 d p|:=by
  simp [freq2,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem actual_mixed_bound(d:AnalyticData)(k l:ℕ)(p:Triple)(z w:ℂ)
    (hz:z∈tubeStrip (margin d))(hw:w∈tubeStrip (margin d)):
    ‖mixedCell d.base k l p z w‖≤‖hotWeight d p‖*momentBound (k+l) (2*margin d):=by
  unfold mixedCell
  simp only [norm_mul,norm_pow,freq1_norm,freq2_norm]
  have A:|gap1 d.base p|^k*|gap2 d.base p|^l≤totalEnergy d.base p^(k+l):=by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (gap1_bounded d.base p) _)
      (pow_le_pow_left₀ (abs_nonneg _) (gap2_bounded d.base p) _)
      (pow_nonneg (abs_nonneg _) _) (pow_nonneg (totalEnergy_nonneg d.base p) _)
  calc
    _≤totalEnergy d.base p^(k+l)*(‖hotWeight d p‖*Real.exp (-2*margin d*totalEnergy d.base p)):=
      mul_le_mul A (actual_complex_bound d p z w hz hw) (norm_nonneg _) (pow_nonneg (totalEnergy_nonneg d.base p) _)
    _=‖hotWeight d p‖*(totalEnergy d.base p^(k+l)*Real.exp (-(2*margin d)*totalEnergy d.base p)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left
      (energy_moment_bound (k+l) (by positivity [margin_pos d]) le_rfl (totalEnergy_nonneg d.base p)) (norm_nonneg _)

theorem actual_mixed_absolute(d:AnalyticData)(k l:ℕ)(z w:ℂ)
    (hz:z∈tubeStrip (margin d))(hw:w∈tubeStrip (margin d)):
    Summable (fun p=>‖mixedCell d.base k l p z w‖):=
  ((actual_hot_summability d).mul_right _).of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun p=>actual_mixed_bound d k l p z w hz hw)

lemma strip_open(η:ℝ):IsOpen (tubeStrip η):=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

lemma strip_convex(η:ℝ):Convex ℝ (tubeStrip η):=by
  change Convex ℝ (Complex.imLm ⁻¹' Ioo (-η) η)
  exact (convex_Ioo _ _).linear_preimage Complex.imLm

lemma actual_phase_derivative(ω:ℝ)(z:ℂ):
    HasDerivAt (complexPhase ω) ((-I*(ω:ℂ))*complexPhase ω z) z:=by
  unfold complexPhase
  convert (((hasDerivAt_id z).const_mul (-I*(ω:ℂ))).cexp) using 1
  · rfl
  · simp;ring

lemma actual_first_cell_deriv(d:Data)(k l:ℕ)(p:Triple)(z w:ℂ):
    HasDerivAt (fun x=>mixedCell d k l p x w) (mixedCell d (k+1) l p z w) z:=by
  have J:=((actual_phase_derivative (gap1 d p) z).const_mul
    (freq1 d p^k*freq2 d p^l*weight d p)).mul_const (complexPhase (gap2 d p) w)
  convert J using 1
  · funext x
    unfold mixedCell complexCell
    ring
  · unfold mixedCell complexCell freq1
    rw [pow_succ]
    ring

lemma actual_second_cell_deriv(d:Data)(k l:ℕ)(p:Triple)(z w:ℂ):
    HasDerivAt (fun x=>mixedCell d k l p z x) (mixedCell d k (l+1) p z w) w:=by
  have J:=(actual_phase_derivative (gap2 d p) w).const_mul
    (freq1 d p^k*freq2 d p^l*weight d p*complexPhase (gap1 d p) z)
  convert J using 1
  · funext x
    unfold mixedCell complexCell
    ring
  · unfold mixedCell complexCell freq2
    rw [pow_succ]
    ring

theorem actual_first_derivative(d:AnalyticData)(k l:ℕ)(z w:ℂ)
    (hz:z∈tubeStrip (margin d))(hw:w∈tubeStrip (margin d)):
    HasDerivAt (fun x=>mixedMoment d.base k l x w) (mixedMoment d.base (k+1) l z w) z:=by
  exact hasDerivAt_tsum_of_isPreconnected (t:=tubeStrip (margin d)) (y₀:=z)
    (g:=fun p x=>mixedCell d.base k l p x w) (g':=fun p x=>mixedCell d.base (k+1) l p x w)
    ((actual_hot_summability d).mul_right (momentBound (k+1+l) (2*margin d)))
    (strip_open _) (strip_convex _).isPreconnected
    (fun p x _=>actual_first_cell_deriv d.base k l p x w)
    (fun p x hx=>actual_mixed_bound d (k+1) l p x w hx hw)
    hz (actual_mixed_absolute d k l z w hz hw).of_norm hz

theorem actual_second_derivative(d:AnalyticData)(k l:ℕ)(z w:ℂ)
    (hz:z∈tubeStrip (margin d))(hw:w∈tubeStrip (margin d)):
    HasDerivAt (mixedMoment d.base k l z) (mixedMoment d.base k (l+1) z w) w:=by
  exact hasDerivAt_tsum_of_isPreconnected (t:=tubeStrip (margin d)) (y₀:=w)
    (g:=fun p x=>mixedCell d.base k l p z x) (g':=fun p x=>mixedCell d.base k (l+1) p z x)
    ((actual_hot_summability d).mul_right (momentBound (k+(l+1)) (2*margin d)))
    (strip_open _) (strip_convex _).isPreconnected
    (fun p x _=>actual_second_cell_deriv d.base k l p z x)
    (fun p x hx=>actual_mixed_bound d k (l+1) p z x hz hx)
    hw (actual_mixed_absolute d k l z w hz hw).of_norm hw

theorem actual_separate_holomorphic(d:AnalyticData)(z w:ℂ)
    (hz:z∈tubeStrip (margin d))(hw:w∈tubeStrip (margin d)):
    HasDerivAt (fun x=>complexCorrelation d.base x w) (mixedMoment d.base 1 0 z w) z ∧
    HasDerivAt (complexCorrelation d.base z) (mixedMoment d.base 0 1 z w) w:=by
  have E:=actual_first_derivative d 0 0 z w hz hw
  have F:=actual_second_derivative d 0 0 z w hz hw
  rw [mixed_zero] at E F
  exact ⟨E,F⟩

lemma actual_real_correlation(d:Data)(t u:ℝ):complexCorrelation d t u=correlator d t u:=by
  unfold complexCorrelation correlator
  apply tsum_congr
  intro p
  rfl

#print axioms actual_mixed_absolute
#print axioms actual_first_derivative
#print axioms actual_second_derivative
#print axioms actual_separate_holomorphic
end AdS5CFT4.SUSY.ThermalTriple
