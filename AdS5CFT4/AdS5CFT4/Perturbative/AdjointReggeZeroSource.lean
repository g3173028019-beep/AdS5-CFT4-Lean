import AdS5CFT4.Perturbative.AdjointReggeZeroMellin
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Source Dixon–Duhr–Pennington arXiv:1207.0186, Eq. (2.15), (4.4),
(4.10). Bind the actual outside-circle profile by conjugate inversion,
and recover the complete zero angular mode of the source adjoint
eigenvalue in its absolutely convergent Euler partial-fraction form.
The equality of this partial-fraction input and the Gamma-log derivative
is a standard special-function identity not derived in this leaf. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real Complex MeasureTheory Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 350000

theorem literal_inverse(w:ℂ):literalProduct w⁻¹=literalProduct w:=by
  unfold literalProduct;rw [inv_inv,mul_comm]

theorem literal_conj(w:ℂ):literalProduct (conj w)=literalProduct w:=by
  unfold literalProduct
  rw [←map_inv₀,←map_one (conj : ℂ→+*ℂ),←map_add,←map_add,norm_conj,norm_conj]
  simp only [map_one]

theorem point_conj_inverse(x θ:ℝ):
    point (Real.exp x) θ=(conj (point (Real.exp (-x)) θ))⁻¹:=by
  unfold point
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,Complex.exp_neg,mul_inv_rev,inv_inv,←Complex.ofReal_inv,←Real.exp_neg,neg_neg]
  ring

theorem actual_literal_fold {x:ℝ}(X:x≠0)(θ:ℝ):
    literalProduct (point (Real.exp (-x)) θ)=logProduct |x| θ:=by
  rcases X.lt_or_gt with N | P
  · rw [abs_of_neg N]
    have H:point (Real.exp (-x)) θ=(conj (point (Real.exp x) θ))⁻¹:=by
      simpa only [neg_neg] using point_conj_inverse (-x) θ
    calc
      _=literalProduct (conj (point (Real.exp x) θ))⁻¹:=congrArg literalProduct H
      _=literalProduct (point (Real.exp x) θ):=by rw [literal_inverse,literal_conj]
      _=logProduct (-x) θ:=by simpa only [neg_neg] using actual_log_product (neg_pos.mpr N) θ
  · rw [abs_of_pos P];exact actual_log_product P θ

def originalZero(ν x:ℝ):ℝ:=
    avg (fun θ=>literalProduct (point (Real.exp (-x)) θ))*Real.cos (2*ν*x)

theorem actual_original_ae(ν:ℝ):originalZero ν=ᵐ[volume]
    (fun x:ℝ=>avg (logProduct |x|)*Real.cos (2*ν*x)):=by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0:ℝ)] with x X
  unfold originalZero
  simp_rw [actual_literal_fold X]

theorem actual_original_transform(ν:ℝ):
    Integrable (originalZero ν) ∧ (∫x,originalZero ν x)=spectrumZero ν:=by
  exact ⟨(folded_L1 ν).congr (actual_original_ae ν).symm,
    (integral_congr_ae (actual_original_ae ν)).trans (folded_transform ν)⟩

def eigenEulerZero(ν:ℝ):ℝ:=∑'n,2*(1/freq n-freq n/(freq n^2+ν^2))

theorem euler_term_zero(n:ℕ)(ν:ℝ):
    2*(1/freq n-freq n/(freq n^2+ν^2))=ν^2*(2*kernelZero n ν):=by
  unfold kernelZero
  field_simp [(freq_pos n).ne',show freq n^2+ν^2≠0 from (add_pos_of_pos_of_nonneg (pow_pos (freq_pos n) _) (sq_nonneg ν)).ne']
  <;>ring

theorem actual_adjoint_zero(ν:ℝ):
    eigenEulerZero ν=ν^2*spectrumZero ν:=by
  unfold eigenEulerZero spectrumZero
  simp_rw [euler_term_zero,tsum_mul_left]

theorem kernelZero_le(n:ℕ)(ν:ℝ):kernelZero n ν≤1/freq n^3:=by
  unfold kernelZero
  apply div_le_div_of_nonneg_left (by norm_num) (pow_pos (freq_pos n) _)
  calc
    _ = freq n*freq n^2:=by ring
    _ ≤ _ :=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ν)) (freq_pos n).le

theorem actual_zero_cont:Continuous spectrumZero:=by
  unfold spectrumZero
  have C (n:ℕ):Continuous (fun ν:ℝ=>2*kernelZero n ν):=by
    unfold kernelZero
    have D:Continuous (fun ν:ℝ=>freq n*(freq n^2+ν^2)):=
      continuous_const.mul (continuous_const.add (continuous_id.pow 2))
    refine continuous_const.mul (continuous_const.div D (fun ν=>?_))
    change freq n*(freq n^2+ν^2)≠0
    exact mul_ne_zero (freq_pos n).ne' (add_pos_of_pos_of_nonneg (pow_pos (freq_pos n) 2) (sq_nonneg ν)).ne'
  apply continuous_tsum C
    (Summable.mul_left 2 (Konishi.zsum (s:=3) (by decide)).summable)
  intro n ν
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [kernelZero_pos n ν])]
  exact mul_le_mul_of_nonneg_left (kernelZero_le n ν) (by norm_num)

theorem actual_zero_origin:spectrumZero 0=2*Konishi.zeta 3:=by
  unfold spectrumZero Konishi.zeta
  rw [tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  unfold kernelZero Konishi.zTerm freq
  ring_nf

theorem actual_source_readout {ν:ℝ}(N:ν≠0):
    (∫x,originalZero ν x)=eigenEulerZero ν/ν^2:=by
  rw [(actual_original_transform ν).2,actual_adjoint_zero]
  field_simp

#print axioms actual_original_transform
#print axioms actual_zero_cont
#print axioms actual_zero_origin
#print axioms actual_source_readout
end AdS5CFT4.Perturbative.AdjointRegge
