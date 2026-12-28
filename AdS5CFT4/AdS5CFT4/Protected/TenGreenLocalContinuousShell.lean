import AdS5CFT4.Protected.TenGreenLocalShellLaplace
import AdS5CFT4.Protected.TenGreenLocalProductShell
/-! Integrate the independently obtained continuous local Fourier
shell profile with the true flat five-dimensional momentum weight.
This is a separate ordinary integral, not an assertion that the
original discrete KK sum can be interchanged with its local limit. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open Real MeasureTheory Set Filter
open scoped Topology

def continuousShell(σ η p:ℝ):ℝ:=
 (sphere4Area/(2*π)^5)*p^4*(p^3*flat (p*σ))*flatAngle (p*η)

lemma shell_read{σ η p:ℝ}(hσ:0<σ)(hη:0<η)(hp:0<p):
 continuousShell σ η p=realShell σ η p/(32*π^5*σ^3*η^3):=by
 unfold continuousShell flat flatAngle realShell
 rw [true_shell_density]
 have H:p*σ=σ*p:=mul_comm p σ
 have E:p*η=η*p:=mul_comm p η
 rw [H,E]
 field_simp [pi_ne_zero,hσ.ne',hη.ne',hp.ne'] <;>ring

def flatTen(σ η:ℝ):ℝ:=3/(2*π^5*(σ^2+η^2)^4)

theorem actual_continuous_shell{σ η:ℝ}(hσ:0<σ)(hη:0<η):
 IntegrableOn (continuousShell σ η) (Ioi 0) ∧
 (∫p in Ioi (0:ℝ),continuousShell σ η p)=flatTen σ η:=by
 obtain ⟨I,E⟩:=actual_shell_moments hσ η
 have J:continuousShell σ η=ᵐ[volume.restrict (Ioi 0)] fun p=>realShell σ η p*(32*π^5*σ^3*η^3)⁻¹:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
   rw [shell_read hσ hη hp,div_eq_mul_inv]
 refine ⟨(I.mul_const _).congr J.symm,?_⟩
 rw [integral_congr_ae J,integral_mul_const,E]
 unfold flatTen
 field_simp [pi_ne_zero,hσ.ne',hη.ne',show σ^2+η^2≠0 by positivity] <;>ring

/-- Literal 10d Green of the original hyperbolic chord and the
round angular cosine, normalized by its previously independently
measured unit source. This prior physical expression, not a
postulated continuum KK sum, is the starting point. -/
def originalProduct(s θ:ℝ):ℝ:=3/(2*π^5*(2*(cosh s-cos θ))^4)
def localChord(σ η h:ℝ):ℝ:=2*(cosh (σ*h)-cos (η*h))/h^2

lemma cosRatio{η:ℝ}(hη:0<η):
 Tendsto (fun h:ℝ=>(1-cos (η*h))/h^2) (𝓝[>] 0) (𝓝 (η^2/2)):=by
 have E:=((S_lead (show 0<η/2 by positivity)).pow 2).const_mul 2
 rw [show 2*(η/2)^2=η^2/2 by ring] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 unfold S
 have H:η*h=2*(η/2*h):=by ring
 have D:1-cos (η*h)=2*sin (η/2*h)^2:=by
   rw [H,cos_two_mul];nlinarith [sin_sq_add_cos_sq (η/2*h)]
 rw [D]
 ring

lemma chord_limit{σ η:ℝ}(hσ:0<σ)(hη:0<η):
 Tendsto (localChord σ η) (𝓝[>] 0) (𝓝 (σ^2+η^2)):=by
 have T:=((B_ratio hσ).add (cosRatio hη)).const_mul 2
 rw [show 2*(σ^2/2+η^2/2)=σ^2+η^2 by ring] at T
 apply T.congr
 intro h
 unfold B localChord
 ring

theorem actual_original_local{σ η:ℝ}(hσ:0<σ)(hη:0<η):
 Tendsto (fun h:ℝ=>h^8*originalProduct (σ*h) (η*h)) (𝓝[>] 0) (𝓝 (flatTen σ η)):=by
 have D:0<σ^2+η^2:=by positivity
 have T:=(tendsto_const_nhds (x:=(3:ℝ))).div (((chord_limit hσ hη).pow 4).const_mul (2*π^5))
   (mul_ne_zero (by positivity) (pow_ne_zero _ D.ne'))
 change Tendsto (fun h=>3/(2*π^5*(localChord σ η h)^4)) (𝓝[>] 0) (𝓝 (flatTen σ η)) at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 have H:0<h:=hh
 have P:0<cosh (σ*h)-cos (η*h):=by
   have C:1<cosh (σ*h):=Real.one_lt_cosh.mpr (mul_ne_zero hσ.ne' H.ne')
   linarith [Real.cos_le_one (η*h)]
 unfold originalProduct localChord
 field_simp [pi_ne_zero,H.ne',P.ne'] <;>ring

theorem actual_continuum_matches_original{σ η:ℝ}(hσ:0<σ)(hη:0<η):
 Tendsto (fun h:ℝ=>h^8*originalProduct (σ*h) (η*h)) (𝓝[>] 0)
 (𝓝 (∫p in Ioi (0:ℝ),continuousShell σ η p)):=by
 rw [(actual_continuous_shell hσ hη).2]
 exact actual_original_local hσ hη

#print axioms actual_continuous_shell
#print axioms actual_continuum_matches_original
end AdS5CFT4.Protected.TenGreen.Local
