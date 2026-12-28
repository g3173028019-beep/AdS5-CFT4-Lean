import AdS5CFT4.SUSY.OTOCSymmetricEdges
import AdS5CFT4.SUSY.OTOCPhysicalMSS
/-! For genuine physical Hermitian probes only one time-ordered
cap is needed, exactly the symmetric boundary correlator of the
MSS argument. The all-real-time bound is still physical input. -/
noncomputable section
open BigOperators Complex Filter Set Asymptotics Matrix
open scoped Topology
namespace AdS5CFT4.SUSY.OTOC
variable {J:Type*} [Fintype J] [DecidableEq J] [Nonempty J]

theorem actual_hermitian_strip_cap(d:TraceData J)(hV:d.Vᴴ=d.V)(hW:d.Wᴴ=d.W)
    (B:ℝ)(h:∀t:ℝ,minusCap d t≤B)(z:ℂ)(hz:|z.im|≤d.β/4):‖physical d z‖≤B:=by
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
    exact (actual_minus_cap d w.re).trans (h _)
  · intro w hw
    have E:w=(w.re:ℂ)+(d.β/4:ℝ)*Complex.I:=by
      apply Complex.ext <;>simp [hw,Complex.mul_re,Complex.mul_im]
    rw [E]
    exact (actual_hermitian_plus_cap d hV hW w.re).trans (h _)

lemma normalized_real(d:TraceData J)(hV:d.Vᴴ=d.V)(hW:d.Wᴴ=d.W)(B t:ℝ):
    normalized d B t=((normalized d B t).re:ℂ):=by
  have H:star (normalized d B t)=normalized d B t:=by
    unfold normalized
    rw [Complex.star_def,map_div₀,Complex.conj_ofReal,←Complex.star_def,actual_OTOC_real d hV hW t]
  have hi:=congrArg Complex.im H
  rw [Complex.star_def,Complex.conj_im] at hi
  apply Complex.ext
  · simp
  · simp
    linarith

theorem actual_Hermitian_MSS_rate(d:TraceData J)(hV:d.Vᴴ=d.V)(hW:d.Wᴴ=d.W)
    {B:ℝ}(hB:0<B)(h:∀t:ℝ,minusCap d t≤B)(t:ℝ)
    (h0:0≤(normalized d B t).re)(h1:(normalized d B t).re<1):
    ‖deriv (normalized d B) t‖/(1-(normalized d B t).re)≤2*Real.pi/d.β:=by
  apply actual_MSS_rate d.βpos (normalized d B) (normalized_analytic d B) _ t
    (normalized d B t).re h0 h1 (normalized_real d hV hW B t)
  intro z hz
  unfold normalized
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB]
  exact (div_le_one hB).mpr (actual_hermitian_strip_cap d hV hW B h z hz.le)

#print axioms actual_hermitian_strip_cap
#print axioms actual_Hermitian_MSS_rate
end AdS5CFT4.SUSY.OTOC
