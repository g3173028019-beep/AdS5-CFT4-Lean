import AdS5CFT4.SUSY.OTOCTraceGrowth
import Mathlib.Analysis.Complex.PhragmenLindelof
/-! Bind the Phragmen–Lindelöf principle to the genuine finite-regulator
OTOC. The uniform edge cap is separate physical input; the analyticity
and growth hypothesis below are proved from the actual spectral trace. -/
noncomputable section
open BigOperators Complex Filter Set Asymptotics
open scoped Topology
namespace AdS5CFT4.SUSY.OTOC
variable {J:Type*} [Fintype J] [DecidableEq J] [Nonempty J]

theorem actual_uniform_strip_cap(d:TraceData J)(B:ℝ)
    (hp:∀t:ℝ,plusCap d t≤B)(hm:∀t:ℝ,minusCap d t≤B)
    (z:ℂ)(hz:|z.im|≤d.β/4):‖physical d z‖≤B:=by
  have hb:=d.βpos
  have H:-(d.β/4)≤z.im ∧ z.im≤d.β/4:=abs_le.mp hz
  apply PhragmenLindelof.horizontal_strip (a:= -d.β/4) (b:=d.β/4)
    (actual_physical_analytic d).diffContOnCl _ _ _ (by linarith [H.1]) H.2
  · refine ⟨0,div_pos Real.pi_pos (by linarith),0,?_⟩
    apply IsBigO.of_bound (stripGrowth d/part d)
    filter_upwards [(eventually_mem_principal (Complex.im ⁻¹' Ioo (-d.β/4) (d.β/4))).filter_mono inf_le_right] with w hw
    have hw':|w.im|≤d.β/4:=abs_le.mpr ⟨by linarith [hw.1.le],hw.2.le⟩
    simpa using actual_physical_growth d w hw'
  · intro w hw
    have E:w=(w.re:ℂ)-(d.β/4:ℝ)*Complex.I:=by
      apply Complex.ext <;>simp [hw,Complex.mul_re,Complex.mul_im] <;>ring
    rw [E]
    exact (actual_minus_cap d w.re).trans (hm _)
  · intro w hw
    have E:w=(w.re:ℂ)+(d.β/4:ℝ)*Complex.I:=by
      apply Complex.ext <;>simp [hw,Complex.mul_re,Complex.mul_im]
    rw [E]
    exact (actual_plus_cap d w.re).trans (hp _)

/-- Normalize by the assumed uniform (e.g. disconnected-factorized)
positive cap, not by a gravity answer or by the OTOC at t=0. -/
def normalized(d:TraceData J)(B:ℝ)(z:ℂ):ℂ:=physical d z/(B:ℂ)

theorem normalized_analytic(d:TraceData J)(B:ℝ):Differentiable ℂ (normalized d B):=
  (actual_physical_analytic d).div_const _

theorem actual_normalized_strip(d:TraceData J){B:ℝ}(hB:0<B)
    (hp:∀t:ℝ,plusCap d t≤B)(hm:∀t:ℝ,minusCap d t≤B)(z:ℂ)
    (hz:|z.im|<d.β/4):‖normalized d B z‖≤1:=by
  unfold normalized
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB]
  exact (div_le_one hB).mpr (actual_uniform_strip_cap d B hp hm z hz.le)

#print axioms actual_uniform_strip_cap
#print axioms actual_normalized_strip
end AdS5CFT4.SUSY.OTOC
