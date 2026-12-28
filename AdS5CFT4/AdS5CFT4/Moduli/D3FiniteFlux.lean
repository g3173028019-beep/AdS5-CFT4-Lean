import AdS5CFT4.Moduli.D3FiniteFluxDerivative
import AdS5CFT4.Moduli.D3MultiFluxLimits
/-! The exact physical RR magnetic flux of an arbitrary finite
multicentre D3 solution on any regular spherical enclosing surface.
Interior stacks contribute their full quantized charge, exterior
stacks exactly zero, without a near/far limiting radius argument. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell
open Real Set Metric MeasureTheory Filter Finset
open scoped Topology BigOperators

theorem actual_shell_derivative {r:ℝ}(rp:0<r)(p:D3Transverse)(off:r≠‖p‖):
 (∫ω:FiveSphere,shellDerivative r p ω ∂sphereMeasure)=
   if ‖p‖<r then -4*π^3/r^5 else 0:=by
 have J:=(actual_integral_shell_jet rp p off).2
 by_cases h:‖p‖<r
 · rw [if_pos h]
   have A:HasDerivAt (fun s:ℝ=>π^3/s^4) (-4*π^3/r^5) r:=by
    have H:=(hasDerivAt_const r (π^3)).div (hasDerivAt_pow 4 r) (pow_ne_zero _ rp.ne')
    apply H.congr_deriv
    norm_num
    field_simp [rp.ne'] <;>ring
   have E:(fun s:ℝ=>π^3/s^4)=ᶠ[𝓝 r](fun s=>∫ω:FiveSphere,shellGreen s p ω ∂sphereMeasure):=by
    filter_upwards [Ioi_mem_nhds h,Ioi_mem_nhds rp] with s hs hp
    rw [(actual_shell_green hp p).2,max_eq_left hs.le]
   exact J.unique (A.congr_of_eventuallyEq E.symm)
 · rw [if_neg h]
   have hd:r<‖p‖:=lt_of_le_of_ne (le_of_not_gt h) off
   have A:HasDerivAt (fun _:ℝ=>π^3/‖p‖^4) 0 r:=hasDerivAt_const _ _
   have E:(fun s:ℝ=>π^3/‖p‖^4)=ᶠ[𝓝 r](fun s=>∫ω:FiveSphere,shellGreen s p ω ∂sphereMeasure):=by
    filter_upwards [Iio_mem_nhds hd,Ioi_mem_nhds rp] with s hs hp
    rw [(actual_shell_green hp p).2,max_eq_right hs.le]
   exact J.unique (A.congr_of_eventuallyEq E.symm)

theorem actual_shell_pole_flux(gs C:ℝ){r:ℝ}(rp:0<r)(p:D3Transverse)(off:r≠‖p‖):
 Integrable (fun ω:FiveSphere=>r^5*angularKernel gs C (r • ω.val-p) ω) sphereMeasure ∧
 (∫ω:FiveSphere,r^5*angularKernel gs C (r • ω.val-p) ω ∂sphereMeasure)=
   if ‖p‖<r then 4*π^3*C/gs else 0:=by
 have E(ω:FiveSphere):r^5*angularKernel gs C (r • ω.val-p) ω=
   (-r^5*C/gs)*shellDerivative r p ω:=by unfold shellDerivative angularKernel;ring
 simp_rw [E]
 refine ⟨(actual_integral_shell_jet rp p off).1.const_mul _,?_⟩
 rw [integral_const_mul,actual_shell_derivative rp p off]
 by_cases h:‖p‖<r
 · rw [if_pos h,if_pos h]
   field_simp [rp.ne'] <;>ring
 · simp [h]

theorem actual_finite_multicentre_flux {K:ℕ}(gs h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
 (p:D3Transverse){r:ℝ}(rp:0<r)(off:∀i,r≠‖P i-p‖):
 fluxAround gs h P Q p r=(4*π^3/gs)*∑i:Fin K,if ‖P i-p‖<r then Q i else 0:=by
 have reg(ω:FiveSphere)(i:Fin K):p+r • ω.val≠P i:=by
  intro E
  have D:P i-p=r • ω.val:=by rw [←E];abel
  have S:‖P i-p‖=r:=by
   rw [D,norm_smul,Real.norm_eq_abs,abs_of_pos rp,norm_eq_of_mem_sphere,mul_one]
  exact off i S.symm
 rw [actual_flux_read gs h P Q p r reg]
 have E(ω:FiveSphere)(i:Fin K):p+r • ω.val-P i=r • ω.val-(P i-p):=by abel
 simp_rw [E]
 have Ig(i:Fin K):Integrable (fun ω:FiveSphere=>r^5*angularKernel gs (Q i) (r • ω.val-(P i-p)) ω) sphereMeasure:=
   (actual_shell_pole_flux gs (Q i) rp (P i-p) (off i)).1
 rw [integral_finsetSum univ (fun i _=>Ig i)]
 simp_rw [(actual_shell_pole_flux gs (Q _) rp (P _-p) (off _)).2,mul_sum]
 apply sum_congr rfl
 intro i _
 by_cases H:‖P i-p‖<r <;>simp [H] <;>ring

theorem actual_integer_enclosure {K:ℕ}{gs α:ℝ}(gsp:0<gs)(ap:0<α)
 (h:ℝ)(P:Fin K→D3Transverse)(N:Fin K→ℕ)(p:D3Transverse)
 {r:ℝ}(rp:0<r)(off:∀i,r≠‖P i-p‖):
 fluxAround gs h P (fun i=>d3Charge gs α (N i)) p r=
  (2*π)^4*α^2*∑i:Fin K,if ‖P i-p‖<r then (N i:ℝ) else 0:=by
 rw [actual_finite_multicentre_flux gs h P _ p rp off,mul_sum,mul_sum]
 apply sum_congr rfl
 intro i _
 by_cases H:‖P i-p‖<r
 · simp [H,d3Charge]
   field_simp [gsp.ne'] <;>ring
 · simp [H]

#print axioms actual_shell_derivative
#print axioms actual_finite_multicentre_flux
#print axioms actual_integer_enclosure
end AdS5CFT4.Moduli.Multi.Shell
