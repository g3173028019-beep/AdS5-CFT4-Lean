import AdS5CFT4.Gauge.HYHaackYarom
import AdS5CFT4.Gauge.BulkSoundDispersion
/-! Independent true sound-pole comparison of the nonlinear stress readout.
The archived BulkSoundRelaxation derives the more general BRSSS matching
iff, including the viscous shear normalization. Here specialize its
physical polynomial at the independently derived nonlinear relaxation
coefficient and use the very same actual BulkSound cubic result, without
rebuilding the unrelated shear-channel dependency tree. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity
open Real Complex Filter Set Row
open scoped Topology
def acousticBR (th q c:ℂ):=(1-(2/3:ℂ)*th*q^2)*c^2+(2/3:ℂ)*I*q*c-1/3
theorem sound_HY {η T:ℝ} (hT:0<T) {b:ℂ} (hb:b^2=1/3) {c:ℂ→ℂ}
    (cb:c 0=b) (cd:HasDerivAt c (-I/3) 0)
    (root:∀ᶠ q in 𝓝 (0:ℂ),BulkSound.evans (c q) q=0):
    Tendsto (fun q=>acousticBR (2*π*T*relaxation T:ℝ) q (c q)/q^2) (𝓝[≠] 0) (𝓝 0) ∧
    2*η*relaxation T-4*lambda1 η T-lambda2 η T=0:=by
  refine ⟨?_,(nonlinear_coefficients (η:=η) hT).2.2.2⟩
  have th:((2*π*T*relaxation T:ℝ):ℂ)=2-(Real.log 2:ℂ):=by
    simp only [relaxation,transport];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero,Complex.ofReal_ne_zero.mpr hT.ne'] <;>ring
  rw [th]
  have C:Tendsto c (𝓝[≠] 0) (𝓝 b):=cb ▸ cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have S:Tendsto (fun q:ℂ=>(c q-b)/q) (𝓝[≠] 0) (𝓝 (-I/3)):=by
    apply cd.tendsto_slope.congr';filter_upwards with q;rw [slope_def_field,cb,sub_zero]
  have J:=BulkSound.sound_cubic hb cb cd root
  have R:=(((J.const_mul (2*b)).add (S.pow 2)).add (S.const_mul ((2/3:ℂ)*I))).sub ((C.pow 2).const_mul ((2/3:ℂ)*(2-(Real.log 2:ℂ))))
  have e:2*b*(b*(3-2*(Real.log 2:ℂ))/6)+(-I/3)^2+(2/3:ℂ)*I*(-I/3)-((2/3:ℂ)*(2-(Real.log 2:ℂ)))*b^2=0:=by
    ring_nf;simp only [I_sq,hb];ring
  rw [e] at R;apply R.congr'
  filter_upwards [self_mem_nhdsWithin] with q nq
  change q≠0 at nq;unfold acousticBR;field_simp [nq];linear_combination -3*hb
#print axioms sound_HY
end AdS5CFT4.Gauge.FluidGravity

