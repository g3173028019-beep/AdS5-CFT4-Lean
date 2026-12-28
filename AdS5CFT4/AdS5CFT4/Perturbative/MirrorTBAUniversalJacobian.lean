import AdS5CFT4.Perturbative.MirrorTBAUniversalKernel
import AdS5CFT4.Protected.ScalarKLRetardedPoisson
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The actual principal-strip shifted universal TBA kernel is a
normalized real integral, by the exact sinh rapidity Jacobian. Reuse
the independent genuine one-dimensional Cauchy approximate identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorTBA
open Real Set Filter MeasureTheory
open AdS5CFT4.Protected.ScalarKL (poisson poisson_scale bounded_poisson_limit)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def warped(G:ℝ)(f:ℝ→ℝ)(t:ℝ):ℝ:=f (Real.arsinh t/a G)

theorem sinh_chart_image {G:ℝ}(H:0<G):(fun u:ℝ=>Real.sinh (a G*u)) '' (univ:Set ℝ)=univ:=by
  ext t
  constructor
  · intro _; trivial
  · intro _
    exact ⟨Real.arsinh t/a G,mem_univ _,by change Real.sinh (a G*(Real.arsinh t/a G))=t; rw [mul_div_cancel₀ (Real.arsinh t) (a_pos H).ne',Real.sinh_arsinh]⟩

theorem ridge_chart {G b:ℝ}(H:0<G)(B:0<Real.cos b)(f:ℝ→ℝ):
    (∫u:ℝ,f u*ridge G b u)=(1/π)*∫t:ℝ,warped G f t*poisson (Real.cos b) t:=by
  let F(t:ℝ):ℝ:=(1/π)*(warped G f t*poisson (Real.cos b) t)
  let φ(u:ℝ):ℝ:=Real.sinh (a G*u)
  have A:=a_pos H
  have D(u:ℝ):HasDerivAt φ (Real.cosh (a G*u)*a G) u:=by
    have D0:HasDerivAt (fun x:ℝ=>a G*x) (a G) u:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul (a G)
    exact (Real.hasDerivAt_sinh (a G*u)).comp u D0
  have J:=integral_image_eq_integral_abs_deriv_smul (s:=univ) (f:=φ)
    MeasurableSet.univ (fun u _=>(D u).hasDerivWithinAt)
    (fun u _ v _ E=>mul_left_cancel₀ A.ne' (Real.sinh_strictMono.injective E)) F
  rw [show φ '' univ=univ from sinh_chart_image H,setIntegral_univ,setIntegral_univ] at J
  rw [←integral_const_mul]
  change (∫u:ℝ,f u*ridge G b u)=∫t:ℝ,F t
  rw [J]
  apply integral_congr_ae
  filter_upwards with u
  unfold F φ warped poisson ridge
  rw [Real.arsinh_sinh, mul_div_cancel_left₀ u A.ne',abs_of_pos (mul_pos (Real.cosh_pos _) A),smul_eq_mul]
  unfold a
  field_simp [pi_ne_zero,show 0<Real.sinh (π*G/2*u)^2+Real.cos b^2 by positivity]
  <;>ring

theorem poisson_mass(c:ℝ)(C:0<c):∫t:ℝ,poisson c t=π:=by
  have E:=poisson_scale c 0 C (fun _=>1)
  simpa only [one_mul,sub_zero,integral_univ_inv_one_add_sq] using E

theorem ridge_mass {G b:ℝ}(H:0<G)(B:0<Real.cos b):
    ∫u:ℝ,ridge G b u=1:=by
  have A:=ridge_chart H B (fun _=>1)
  simpa only [warped,one_mul,poisson_mass _ B,one_div,mul_inv_cancel₀ pi_ne_zero,
    inv_mul_cancel₀ pi_ne_zero] using A

theorem ridge_L1 {G b:ℝ}(H:0<G)(B:0<Real.cos b):Integrable (ridge G b):=by
  apply Integrable.of_integral_ne_zero
  rw [ridge_mass H B]
  exact one_ne_zero

/-- Regulated imaginary-shift distance from the first pole is δ>0
in dimensionless angular units; the physical shifts are ±i(π/2−δ)/a. -/
theorem actual_ridge_limit {G:ℝ}(H:0<G)(f:ℝ→ℝ)(M:ℝ)(hf:Measurable f)
    (C:ContinuousAt f 0)(M0:0≤M)(B:∀u,‖f u‖≤M):
    Tendsto (fun δ:ℝ=>∫u:ℝ,f u*ridge G (π/2-δ) u)
      (𝓝[>] 0) (𝓝 (f 0)):=by
  have A:=a_pos H
  have F:Measurable (warped G f):=hf.comp (Real.continuous_arsinh.div_const (a G)).measurable
  have W:warped G f 0=f 0:=by simp [warped]
  have K:ContinuousAt (warped G f) 0:=by
    unfold warped
    have T:ContinuousAt (fun t:ℝ=>Real.arsinh t/a G) 0:=(Real.continuous_arsinh.div_const (a G)).continuousAt
    apply ContinuousAt.comp_of_eq C T
    simp
  have P:=bounded_poisson_limit (warped G f) 0 M F K M0 (fun t=>B _)
  have S:Tendsto (fun δ:ℝ=>Real.cos (π/2-δ)) (𝓝[>] 0) (𝓝[>] 0):=by
    simp_rw [Real.cos_pi_div_two_sub]
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have T:ContinuousAt Real.sin 0:=Real.continuous_sin.continuousAt
      simpa only [Real.sin_zero] using T.tendsto.mono_left nhdsWithin_le_nhds
    · have E:∀ᶠ δ:ℝ in (𝓝[>] (0:ℝ)),δ<π:=nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)
      filter_upwards [E,self_mem_nhdsWithin] with δ D D0
      exact Real.sin_pos_of_pos_of_lt_pi D0 D
  have V:=(P.comp S).const_mul (1/π)
  simp only [sub_zero,Function.comp_def,W] at V
  rw [show 1/π*(π*f 0)=f 0 by field_simp [pi_ne_zero]] at V
  apply V.congr'
  filter_upwards [S.eventually self_mem_nhdsWithin] with δ D
  exact (ridge_chart H D f).symm

#print axioms ridge_chart
#print axioms actual_ridge_limit
end AdS5CFT4.Perturbative.MirrorTBA
