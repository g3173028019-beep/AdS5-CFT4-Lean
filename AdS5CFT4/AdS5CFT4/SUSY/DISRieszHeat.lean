import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
/-! Actual four-dimensional scalar OPE Fourier transform in a genuine
Schwinger IR regularization. For 0<a<2, truncate the position-space
Schwinger parameter below by σ>0 to get an L¹ profile. Its true Fourier
integral is evaluated by Gaussian Fubini. The unregulated position
power is not L¹ at infinity and is never treated as such. -/
noncomputable section
namespace AdS5CFT4.SUSY.DIS
open Real Complex MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
abbrev Q4:=EuclideanSpace ℝ (Fin 4)
abbrev heatMeasure(σ:ℝ):Measure ℝ:=volume.restrict (Ioi σ)

def disHeatOsc(t:ℝ)(q x:Q4):ℂ:=
  Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2+Complex.I*(⟪q,x⟫:ℂ))
def disHeatCell(a t:ℝ)(q x:Q4):ℂ:=(t^(a-1):ℝ)*disHeatOsc t q x

lemma actual_disHeat_norm(t:ℝ)(q x:Q4):‖disHeatOsc t q x‖=Real.exp (-t*‖x‖^2):=by
  unfold disHeatOsc
  rw [Complex.norm_exp]
  congr 1
  have H:((‖x‖:ℂ)^2).re=‖x‖^2:=by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  simp [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,H]

lemma actual_disHeat_integrable{t:ℝ}(T:0<t)(q:Q4):Integrable (disHeatOsc t q) volume:=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(t:ℂ)) (by exact T) Complex.I q

lemma actual_disHeat_fourier{t:ℝ}(T:0<t)(q:Q4):
    (∫x,disHeatOsc t q x)=(((Real.pi/t)^2)*Real.exp (-‖q‖^2/(4*t)):ℝ):=by
  have H:=GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(t:ℂ)) (show 0<(t:ℂ).re from T) Complex.I q
  unfold disHeatOsc
  rw [H]
  norm_num [Fintype.card_fin,Complex.I_sq]

lemma actual_disHeat_norm_mass{t:ℝ}(T:0<t)(q:Q4):
    (∫x,‖disHeatOsc t q x‖)=(Real.pi/t)^2:=by
  simp_rw [actual_disHeat_norm]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm T]
  rw [show Module.finrank ℝ Q4=4 by simp [Q4]]
  norm_num

lemma actual_disHeatCell_meas(a:ℝ)(q:Q4):Measurable (fun p:ℝ×Q4=>disHeatCell a p.1 q p.2):=by
  unfold disHeatCell disHeatOsc
  fun_prop

lemma actual_disHeat_weighted_norm(a t:ℝ)(T:0<t)(q:Q4):
    (∫x,‖disHeatCell a t q x‖)=Real.pi^2*t^(a-3):=by
  unfold disHeatCell
  simp_rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rpow_nonneg T.le _)]
  rw [integral_const_mul,actual_disHeat_norm_mass T q]
  have E:t^(a-3)=t^(a-1)/t^2:=by
    rw [show a-3=(a-1)-2 by ring,rpow_sub T,show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast]
  rw [E]
  ring

theorem actual_disHeat_Fubini{a σ:ℝ}(A:a<2)(S:0<σ)(q:Q4):
    Integrable (fun p:ℝ×Q4=>disHeatCell a p.1 q p.2) ((heatMeasure σ).prod volume):=by
  apply (integrable_prod_iff (actual_disHeatCell_meas a q).aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (actual_disHeat_integrable (S.trans ht) q).const_mul ((t^(a-1):ℝ):ℂ)
  · apply Integrable.congr ((integrableOn_Ioi_rpow_of_lt (a:=a-3) (by linarith) S).const_mul (Real.pi^2))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (actual_disHeat_weighted_norm a t (S.trans ht) q).symm

def schwingerCutProfile(a σ:ℝ)(x:Q4):ℝ:=
  (∫t in Ioi σ,t^(a-1)*Real.exp (-t*‖x‖^2))/Real.Gamma a

def schwingerCutFourier(a σ:ℝ)(q:Q4):ℂ:=
  ∫x,(schwingerCutProfile a σ x:ℂ)*Complex.exp (Complex.I*(⟪q,x⟫:ℂ))

lemma actual_disCut_inner(a σ:ℝ)(q x:Q4):
    (∫t,disHeatCell a t q x ∂heatMeasure σ)=
      ((∫t in Ioi σ,t^(a-1)*Real.exp (-t*‖x‖^2)):ℝ)*Complex.exp (Complex.I*(⟪q,x⟫:ℂ)):=by
  have H:(fun t:ℝ=>disHeatCell a t q x)=fun t:ℝ=>
      ((t^(a-1)*Real.exp (-t*‖x‖^2):ℝ):ℂ)*Complex.exp (Complex.I*(⟪q,x⟫:ℂ)):=by
    funext t
    unfold disHeatCell disHeatOsc
    push_cast
    rw [Complex.exp_add]
    ring
  have K:(∫t:ℝ,((t^(a-1)*Real.exp (-t*‖x‖^2):ℝ):ℂ) ∂heatMeasure σ)=
    ((∫t:ℝ,t^(a-1)*Real.exp (-t*‖x‖^2) ∂heatMeasure σ:ℝ):ℂ):=integral_ofReal
  rw [H,integral_mul_const,K]

theorem actual_disCut_integrable{a σ:ℝ}(A:a<2)(S:0<σ)(q:Q4):
    Integrable (fun x=>(schwingerCutProfile a σ x:ℂ)*Complex.exp (Complex.I*(⟪q,x⟫:ℂ))) volume:=by
  have L:Integrable (fun x:Q4=>∫t,disHeatCell a t q x ∂heatMeasure σ) volume:=
    (actual_disHeat_Fubini A S q).integral_prod_right
  apply (L.const_mul ((Real.Gamma a:ℂ)⁻¹)).congr
  filter_upwards with x
  rw [actual_disCut_inner,schwingerCutProfile,Complex.ofReal_div]
  ring

theorem actual_disCut_fourier{a σ:ℝ}(A:a<2)(S:0<σ)(q:Q4):
    schwingerCutFourier a σ q=
      (((Real.pi^2/Real.Gamma a)*(∫t in Ioi σ,t^(a-3)*Real.exp (-‖q‖^2/(4*t)))):ℝ):=by
  unfold schwingerCutFourier
  have E:(fun x:Q4=>(schwingerCutProfile a σ x:ℂ)*Complex.exp (Complex.I*(⟪q,x⟫:ℂ)))=
      fun x=>(Real.Gamma a:ℂ)⁻¹*(∫t,disHeatCell a t q x ∂heatMeasure σ):=by
    funext x
    rw [actual_disCut_inner,schwingerCutProfile,Complex.ofReal_div]
    ring
  rw [E,integral_const_mul,←integral_integral_swap (actual_disHeat_Fubini A S q)]
  have J:(∫t,∫x,disHeatCell a t q x ∂volume ∂heatMeasure σ)=
      ((∫t in Ioi σ,Real.pi^2*(t^(a-3)*Real.exp (-‖q‖^2/(4*t)))):ℝ):=by
    have K:(∫t:ℝ,((Real.pi^2*(t^(a-3)*Real.exp (-‖q‖^2/(4*t))):ℝ):ℂ) ∂heatMeasure σ)=
      ((∫t:ℝ,Real.pi^2*(t^(a-3)*Real.exp (-‖q‖^2/(4*t))) ∂heatMeasure σ:ℝ):ℂ):=integral_ofReal
    change _=((∫t:ℝ,Real.pi^2*(t^(a-3)*Real.exp (-‖q‖^2/(4*t))) ∂heatMeasure σ:ℝ):ℂ)
    rw [←K]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have T:0<t:=S.trans ht
    unfold disHeatCell
    rw [integral_const_mul,actual_disHeat_fourier T q]
    have F:t^(a-3)=t^(a-1)/t^2:=by
      rw [show a-3=(a-1)-2 by ring,rpow_sub T,show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast]
    rw [F]
    push_cast
    ring
  rw [J,integral_const_mul]
  push_cast
  ring

#print axioms actual_disHeat_Fubini
#print axioms actual_disCut_integrable
#print axioms actual_disCut_fourier
end AdS5CFT4.SUSY.DIS
