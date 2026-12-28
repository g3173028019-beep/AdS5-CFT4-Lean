import AdS5CFT4.Moduli.D3ShellMean
import AdS5CFT4.Moduli.D3MultiFluxKernels
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Genuine finite-radius magnetic Gauss measurement: differentiate
the actual normalized shell Green function at a radius not containing
a source on its surface. No unproved divergence theorem on a singular
punctured region is needed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell
open Real Set Metric MeasureTheory Filter
open scoped Topology

local instance : IsFiniteMeasure sphereMeasure :=
 inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def shellDerivative(s:ℝ)(p:D3Transverse)(ω:FiveSphere):ℝ:=
 -angularKernel 1 1 (s • ω.val-p) ω

theorem shell_directional_jet {s:ℝ}(p:D3Transverse)(ω:FiveSphere)(h:s • ω.val-p≠0):
 HasDerivAt (fun t=>shellGreen t p ω) (shellDerivative s p ω) s:=by
 let w:=s • ω.val-p
 have G:=radialH_directional 0 1 (u:=w) h ω.val
 have G':HasDerivAt (fun t=>radialH 0 1 (w+t • ω.val))
    (-4*1*transverseDot w ω.val/(transverseSq w)^3) (s-s):=by simpa using G
 have T:HasDerivAt (fun t:ℝ=>t-s) 1 s:=by simpa using (hasDerivAt_id s).sub_const s
 have J:=G'.comp (h:=fun t:ℝ=>t-s) s T
 have E:(fun t=>radialH 0 1 (w+(t-s) • ω.val))=(fun t=>shellGreen t p ω):=by
  funext t
  have U:w+(t-s) • ω.val=t • ω.val-p:=by
   dsimp [w];rw [sub_smul];abel
  rw [U]
  simp [radialH,shellGreen,transverseSq_norm,←pow_mul]
 convert J using 1
 · exact E.symm
 · unfold shellDerivative angularKernel
   rw [transverseDot_inner,transverseSq_norm,←pow_mul]
   dsimp [w]
   ring

theorem local_separation {r:ℝ}(rp:0<r)(p:D3Transverse)(off:r≠‖p‖):
 ∃ε:ℝ,0<ε ∧ ∀s∈ball r ε,0<s ∧ ∀ω:FiveSphere,ε≤‖s • ω.val-p‖:=by
 let ε:=min (r/2) (|r-‖p‖|/2)
 have ep:0<ε:=lt_min (by positivity) (by positivity [abs_pos.mpr (sub_ne_zero.mpr off)])
 refine ⟨ε,ep,?_⟩
 intro s hs
 have H:|s-r|<ε:=by simpa [Real.dist_eq] using (mem_ball.mp hs)
 have A:ε≤r/2:=min_le_left _ _
 have B:ε≤|r-‖p‖|/2:=min_le_right _ _
 have sp:0<s:=by linarith [(abs_lt.mp H).1]
 refine ⟨sp,?_⟩
 intro ω
 have C:|r-‖p‖|≤|s-r|+|s-‖p‖|:=by
  rw [show r-‖p‖= -(s-r)+(s-‖p‖) by ring]
  have A:=abs_add_le (-(s-r)) (s-‖p‖)
  rwa [abs_neg] at A
 have D:ε≤|s-‖p‖|:=by linarith
 have L:|‖s • ω.val‖-‖p‖|≤‖s • ω.val-p‖:=abs_norm_sub_norm_le _ _
 rw [norm_smul,Real.norm_eq_abs,abs_of_pos sp,norm_eq_of_mem_sphere,mul_one] at L
 exact D.trans L

theorem actual_integral_shell_jet {r:ℝ}(rp:0<r)(p:D3Transverse)(off:r≠‖p‖):
 Integrable (shellDerivative r p) sphereMeasure ∧
 HasDerivAt (fun s=>∫ω:FiveSphere,shellGreen s p ω ∂sphereMeasure)
   (∫ω:FiveSphere,shellDerivative r p ω ∂sphereMeasure) r:=by
 obtain ⟨ε,ep,H⟩:=local_separation rp p off
 let U:=ball r ε
 have rU:r∈U:=mem_ball_self ep
 have sep(s:ℝ)(hs:s∈U)(ω:FiveSphere):s • ω.val-p≠0:=
   norm_pos_iff.mp (ep.trans_le ((H s hs).2 ω))
 have fm:∀ᶠ s in 𝓝 r,AEStronglyMeasurable (shellGreen s p) sphereMeasure:=by
  filter_upwards [ball_mem_nhds r ep] with s hs
  exact (actual_shell_green (H s hs).1 p).1.aestronglyMeasurable
 have fi:Integrable (shellGreen r p) sphereMeasure:=(actual_shell_green rp p).1
 have gm:AEStronglyMeasurable (shellDerivative r p) sphereMeasure:=
   ((kernel_measurable 1 1 (fun ω=>r • ω.val-p) (by fun_prop)).neg).aestronglyMeasurable
 have b:∀ᵐ ω ∂sphereMeasure,∀s∈U,‖shellDerivative s p ω‖≤4/ε^5:=by
  filter_upwards [] with ω
  intro s hs
  rw [Real.norm_eq_abs,shellDerivative,abs_neg]
  calc
    _≤|4*1/1|/‖s • ω.val-p‖^5:=bound_kernel 1 1 (sep s hs ω) ω
    _≤4/ε^5:=by
     norm_num
     exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ep _) (pow_le_pow_left₀ ep.le ((H s hs).2 ω) _)
 have D:∀ᵐ ω ∂sphereMeasure,∀s∈U,HasDerivAt (fun t=>shellGreen t p ω) (shellDerivative s p ω) s:=
   ae_of_all _ fun ω s hs=>shell_directional_jet p ω (sep s hs ω)
 exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun s=>shellGreen s p)
  (F':=fun s=>shellDerivative s p) (bound:=fun _=>4/ε^5)
  (ball_mem_nhds r ep) fm fi gm b (integrable_const _) D

#print axioms shell_directional_jet
#print axioms actual_integral_shell_jet
end AdS5CFT4.Moduli.Multi.Shell
