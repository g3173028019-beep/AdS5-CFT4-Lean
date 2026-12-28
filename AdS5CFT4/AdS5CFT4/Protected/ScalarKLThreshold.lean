import AdS5CFT4.Protected.ScalarKLPositiveEnergy
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Actual positive-frequency spectral threshold at fixed spatial
momentum magnitude p≥0. On μ>0 the mass shell E=√(p²+μ)
is strictly positive and E>p. The Jacobian dμ=2E dE precisely
cancels the independent free scalar shell factor 1/(2E).
No distributional product at the light cone is required. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real
def energyMap(p e:ℝ):ℝ:=e^2-p^2
lemma energy_image(p:ℝ)(hp:0≤p):energyMap p '' Ioi p=Ioi 0:=by
  ext μ;constructor
  · rintro ⟨e,he,rfl⟩;change 0<e^2-p^2
    have H:p<e:=he
    nlinarith
  · intro hμ;have h:0<μ:=hμ
    have S:0≤p^2+μ:=by positivity
    have E:p<Real.sqrt (p^2+μ):=by
      by_contra! E
      nlinarith [Real.sq_sqrt S,Real.sqrt_nonneg (p^2+μ)]
    refine ⟨Real.sqrt (p^2+μ),E,?_⟩
    unfold energyMap;rw [Real.sq_sqrt S];ring
lemma energy_injective(p:ℝ)(hp:0≤p):InjOn (energyMap p) (Ioi p):=by
  intro x hx y hy E
  have X:0<x:=lt_of_le_of_lt hp hx
  have Y:0<y:=lt_of_le_of_lt hp hy
  unfold energyMap at E
  nlinarith
lemma energy_jet(p e:ℝ):HasDerivAt (energyMap p) (2*e) e:=by
  convert ((hasDerivAt_pow 2 e).sub_const (p^2)) using 1 <;>first | rfl | norm_num
def energyDensity(d p e:ℝ):ℝ:=density d (energyMap p e)
theorem positive_energy_threshold(d p τ:ℝ)(hp:0≤p):
    (∫μ:ℝ in Ioi 0,density d μ*shell τ p μ)=∫e:ℝ in Ioi p,energyDensity d p e*Real.exp (-e*τ):=by
  have E:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi p) (f:=energyMap p) measurableSet_Ioi
    (fun e _=>(energy_jet p e).hasDerivWithinAt) (energy_injective p hp) (fun μ:ℝ=>density d μ*shell τ p μ)
  rw [energy_image p hp] at E
  rw [E]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro e he
  have H:0<e:=lt_of_le_of_lt hp he
  change |2*e| • (density d (energyMap p e)*shell τ p (energyMap p e))=energyDensity d p e*Real.exp (-e*τ)
  unfold shell energyDensity energyMap
  rw [show p^2+(e^2-p^2)=e^2 by ring,Real.sqrt_sq H.le,abs_of_pos (by positivity:0<2*e)]
  simp only [smul_eq_mul]
  field_simp [H.ne'] <;>ring
theorem positive_threshold_density(d p e:ℝ)(hd:1<d)(hp:0≤p)(he:p<e):0<energyDensity d p e:=by
  unfold energyDensity
  apply density_pos d _ hd
  unfold energyMap;nlinarith
lemma zero_energy_power(d e:ℝ)(he:0<e):energyDensity d 0 e=rhoFactor d*e^(2*d-4):=by
  unfold energyDensity energyMap density
  simp only [zero_pow (by decide:2≠0),sub_zero]
  rw [←Real.rpow_natCast,←Real.rpow_mul he.le]
  congr 2;push_cast;ring
theorem true_zero_momentum_spectrum(d τ:ℝ)(hd:3/2<d)(hτ:0<τ):
    (∫μ:ℝ in Ioi 0,density d μ*shell τ 0 μ)=
      rhoFactor d*Real.Gamma (2*d-3)*τ^(3-2*d):=by
  rw [positive_energy_threshold d 0 τ (by norm_num)]
  have E:(∫e:ℝ in Ioi 0,energyDensity d 0 e*Real.exp (-e*τ))=
      rhoFactor d*(∫e:ℝ in Ioi 0,e^((2*d-3)-1)*Real.exp (-(τ*e))):=by
    rw [←integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro e he
    change energyDensity d 0 e*Real.exp (-e*τ)=rhoFactor d*(e^((2*d-3)-1)*Real.exp (-(τ*e)))
    rw [zero_energy_power d e he,show 2*d-3-1=2*d-4 by ring,
      show -e*τ=-(τ*e) by ring]
    ring
  rw [E,Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith:0<2*d-3) hτ,
    one_div,Real.inv_rpow hτ.le,←Real.rpow_neg hτ.le]
  rw [show -(2*d-3)=3-2*d by ring]
  ring
#print axioms positive_energy_threshold
#print axioms positive_threshold_density
#print axioms true_zero_momentum_spectrum
end AdS5CFT4.Protected.ScalarKL
