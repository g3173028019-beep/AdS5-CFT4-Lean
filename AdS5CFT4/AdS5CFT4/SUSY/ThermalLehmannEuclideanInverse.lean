import AdS5CFT4.SUSY.ThermalLehmannHolomorphic
import AdS5CFT4.SUSY.ThermalLehmannFrequencyRead
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Exact Euclidean-to-real-time uniqueness in the
thermal strip. If two actual thermal Lehmann datasets
at the same β agree on the interior Euclidean imaginary
time interval, holomorphic identity forces their actual
midpoint time correlators and aggregate gap spectral
measures to agree. No quantitative stability of analytic
continuation or reconstruction of individual states is
asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology

lemma openStrip_open(d:Data):IsOpen (openStrip d):=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

lemma openStrip_convex(d:Data):Convex ℝ (openStrip d):=by
  change Convex ℝ (Complex.imLm ⁻¹' Ioo (-d.beta) 0)
  exact (convex_Ioo _ _).linear_preimage Complex.imLm

def euclideanTime(s:ℝ):ℂ:=-Complex.I*(s:ℂ)

lemma euclidean_im(s:ℝ):(euclideanTime s).im= -s:=by
  simp [euclideanTime,Complex.mul_im]

lemma euclidean_mid(d:Data):euclideanTime (d.beta/2)∈openStrip d:=by
  unfold openStrip
  rw [mem_setOf_eq,euclidean_im]
  constructor <;>linarith [d.beta_pos]

lemma equal_openStrip(d e:Data)(B:d.beta=e.beta):openStrip d=openStrip e:=by
  ext z
  simp [openStrip,B]

lemma euclidean_nearby(d:Data){ε:ℝ}(E:0<ε):
    ∃s:ℝ,0<s∧s<d.beta∧euclideanTime s≠euclideanTime (d.beta/2)∧
      dist (euclideanTime s) (euclideanTime (d.beta/2))<ε:=by
  let h:ℝ:=min ε (d.beta/2)/2
  have F:0<min ε (d.beta/2):=lt_min E (by linarith [d.beta_pos])
  have H:0<h:=by dsimp [h];linarith
  have L:min ε (d.beta/2)≤ε:=min_le_left _ _
  have U:min ε (d.beta/2)≤d.beta/2:=min_le_right _ _
  let s:ℝ:=d.beta/2+h
  refine ⟨s,?_,?_,?_,?_⟩
  · dsimp [s];linarith [d.beta_pos]
  · dsimp [s,h] at *
    linarith [d.beta_pos]
  · intro N
    have J:=congrArg Complex.im N
    rw [euclidean_im,euclidean_im] at J
    dsimp [s] at J
    linarith
  · rw [dist_eq_norm]
    have V:euclideanTime s-euclideanTime (d.beta/2)=-Complex.I*(h:ℂ):=by
      unfold euclideanTime s
      push_cast
      ring
    rw [V,Complex.norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg H.le,one_mul]
    dsimp [h] at *
    linarith

theorem actual_euclidean_unique(d e:Data)(B:d.beta=e.beta)
    (E:∀s:ℝ,0<s→s<d.beta→correlator d (euclideanTime s)=correlator e (euclideanTime s)):
    EqOn (correlator d) (correlator e) (openStrip d):=by
  have D:AnalyticOnNhd ℂ (correlator d) (openStrip d):=
    (actual_thermal_holomorphic d).analyticOnNhd (openStrip_open d)
  have G:AnalyticOnNhd ℂ (correlator e) (openStrip d):=by
    rw [equal_openStrip d e B]
    exact (actual_thermal_holomorphic e).analyticOnNhd (openStrip_open e)
  apply D.eqOn_of_preconnected_of_mem_closure G (openStrip_convex d).isPreconnected (euclidean_mid d)
  rw [Metric.mem_closure_iff]
  intro ε H
  obtain ⟨s,S,U,N,V⟩:=euclidean_nearby d H
  exact ⟨euclideanTime s,⟨E s S U,N⟩,by rwa [dist_comm]⟩

lemma mid_interior(d:Data)(t:ℝ):((t:ℂ)-Complex.I*(d.beta/2:ℝ))∈openStrip d:=by
  unfold openStrip
  simp only [mem_setOf_eq,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,zero_sub]
  constructor <;>linarith [d.beta_pos]

theorem actual_euclidean_mid_unique(d e:Data)(B:d.beta=e.beta)
    (E:∀s:ℝ,0<s→s<d.beta→correlator d (euclideanTime s)=correlator e (euclideanTime s)):
    midCorrelator d=midCorrelator e:=by
  funext t
  rw [actual_mid_correlator,actual_mid_correlator,←B]
  exact actual_euclidean_unique d e B E (mid_interior d t)

theorem actual_euclidean_gap_unique(d e:Data)(B:d.beta=e.beta)
    (E:∀s:ℝ,0<s→s<d.beta→correlator d (euclideanTime s)=correlator e (euclideanTime s)):
    spectralMass d=spectralMass e:=by
  have H:=actual_euclidean_mid_unique d e B E
  have K(ν:ℝ):frequencyAverage d ν=frequencyAverage e ν:=by
    funext T
    simp [frequencyAverage,shiftedCorrelator,H]
  funext ω
  have D:=actual_frequency_inverse d ω
  have F:=actual_frequency_inverse e ω
  rw [B,K ω] at D
  exact Complex.ofReal_inj.mp (tendsto_nhds_unique D F)

#print axioms actual_euclidean_unique
#print axioms actual_euclidean_gap_unique
end AdS5CFT4.SUSY.ThermalLehmann
