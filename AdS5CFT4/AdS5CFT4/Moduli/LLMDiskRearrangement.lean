import AdS5CFT4.Moduli.LLMDiskPolar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! Sharp same-area bound for the literal LLM point readout, from
its positive strictly radial decreasing kernel and actual planar
Lebesgue measure. The bound applies to arbitrary measurable
finite-area black domains, not only assumed circular ansätze. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Rearrangement
open Real Metric Set MeasureTheory Filter

def kernel(w:ℂ)(y:ℝ)(p:ℂ):ℝ:=K y (w-p)
def contrast(D:Set ℂ)(w:ℂ)(y R:ℝ):ℂ→ℝ:=D.indicator (fun p=>kernel w y p-rad y R)

theorem strict_radial {y s t:ℝ}(hy:0<y)(hs:0≤s)(hst:s<t):rad y t<rad y s:=by
  unfold rad
  have ht:0<t:=hs.trans_lt hst
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  apply mul_lt_mul_of_pos_left _ pi_pos
  have hsq:s^2<t^2:=by nlinarith [mul_pos (sub_pos.mpr hst) (add_pos_of_nonneg_of_pos hs ht)]
  have H:s^2+y^2<t^2+y^2:=by linarith
  exact pow_lt_pow_left₀ H (by positivity) (by decide)

theorem radial_distance(w p:ℂ)(y:ℝ):kernel w y p=rad y (dist p w):=by
  rw [kernel,K,dist_eq_norm,norm_sub_rev]

theorem on_disk {w p:ℂ}{y R:ℝ}(hy:0<y)(h:p∈closedBall w R):rad y R≤kernel w y p:=by
  rw [radial_distance]
  rcases lt_or_eq_of_le (mem_closedBall.mp h) with e|e
  · exact (strict_radial hy dist_nonneg e).le
  · rw [e]

theorem outside_disk {w p:ℂ}{y R:ℝ}(hy:0<y)(hr:0≤R)(h:p∉closedBall w R):kernel w y p<rad y R:=by
  rw [radial_distance]
  exact strict_radial hy hr (lt_of_not_ge (fun h' => h (mem_closedBall.mpr h')))

theorem contrast_bound (D:Set ℂ)(w p:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R):
    contrast D w y R p≤contrast (closedBall w R) w y R p:=by
  by_cases hD:p∈D <;> by_cases hB:p∈closedBall w R
  · simp [contrast,hD,hB]
  · simp only [contrast,indicator_of_mem hD,indicator_of_notMem hB]
    linarith [outside_disk hy hr hB]
  · simp only [contrast,indicator_of_notMem hD,indicator_of_mem hB]
    linarith [on_disk hy hB]
  · simp [contrast,hD,hB]

theorem kernel_integrable(w:ℂ){y:ℝ}(hy:0<y):Integrable (kernel w y):=
  ((volume:Measure ℂ).measurePreserving_sub_left w).integrable_comp_of_integrable (K_int hy)

theorem contrast_integrable {D:Set ℂ}(dm:MeasurableSet D)(df:volume D≠⊤)(w:ℂ){y R:ℝ}(hy:0<y):
    Integrable (contrast D w y R):=by
  rw [contrast,integrable_indicator_iff dm]
  exact (kernel_integrable w hy).integrableOn.sub (integrableOn_const df)

theorem contrast_integral {D:Set ℂ}(dm:MeasurableSet D)(df:volume D≠⊤)(w:ℂ){y R:ℝ}(hy:0<y):
    (∫p,contrast D w y R p)=filling D w y-rad y R*(volume D).toReal:=by
  rw [contrast,integral_indicator dm,integral_sub (kernel_integrable w hy).integrableOn
    (integrableOn_const df (C:=rad y R)),setIntegral_const,filling_original dm]
  change (∫p in D,K y (w-p))-(volume.real D)*rad y R=_
  rw [Measure.real,mul_comm (volume D).toReal]

theorem actual_integral_bound {D:Set ℂ}(dm:MeasurableSet D)(w:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R)
    (area:volume D=volume (closedBall w R)):
    filling D w y≤filling (closedBall w R) w y:=by
  have df:volume D≠⊤:=by rw [area];exact measure_closedBall_lt_top.ne
  have H:=integral_mono (contrast_integrable dm df w (R:=R) hy)
      (contrast_integrable measurableSet_closedBall measure_closedBall_lt_top.ne w (R:=R) hy)
      (fun p=>contrast_bound D w p hy hr)
  rw [contrast_integral dm df w hy,contrast_integral measurableSet_closedBall measure_closedBall_lt_top.ne w hy,area] at H
  linarith

theorem exact_disk_value (w:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R):
    filling (closedBall w R) w y=R^2/(R^2+y^2):=by
  have E:seen ((closedBall w R)ᶜ) w={p:ℂ|R<‖p‖}:=by
    ext p
    change w-p∉closedBall w R ↔ R<‖p‖
    rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg,not_le]
  have J:=complement (D:=closedBall w R) measurableSet_closedBall w hy
  rw [filling,E,K_tail hy hr] at J
  have H:0<R^2+y^2:=by positivity
  calc
    filling (closedBall w R) w y=1-y^2/(R^2+y^2):=by linarith
    _=_:=by field_simp;ring

theorem sharp_z_minimum {D:Set ℂ}(dm:MeasurableSet D)(w:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R)
    (area:volume D=ENNReal.ofReal (π*R^2)):
    (y^2-R^2)/(2*(R^2+y^2))≤zfield D w y:=by
  have A:volume D=volume (closedBall w R):=by rw [area,Complex.volume_closedBall,ENNReal.ofReal_mul pi_nonneg,ENNReal.ofReal_pow hr,mul_comm,ENNReal.coe_nnreal_eq NNReal.pi,NNReal.coe_real_pi]
  have H:=actual_integral_bound dm w hy hr A
  rw [exact_disk_value w hy hr] at H
  unfold zfield
  calc
    _=1/2-R^2/(R^2+y^2):=by field_simp;ring
    _≤_:=by linarith

#print axioms actual_integral_bound
#print axioms sharp_z_minimum
end AdS5CFT4.Moduli.LLM.Rearrangement
