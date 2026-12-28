import AdS5CFT4.Gauge.BulkSoundEFGauge
import AdS5CFT4.Gauge.BulkSoundBranch
/-! The physical EF recovery determinant stays nonzero at the
*actual acoustic Evans zeros*, not merely at arbitrary nominal
hydrodynamic coefficients. Small nonzero momentum is essential. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex Filter Set
open scoped Topology

def sPar(c q:ℂ):ℂ:= -2*I*c*q
def pPar(q:ℂ):ℂ:=2*I*q

theorem horizon_det_acoustic(c q:ℂ):
    (recoverMatrix 1 (sPar c q) (pPar q)).det=
      -(q*(-4*q-6*I*c))*(4*q^2*(3*c^2-2)):=by
  rw [actual_horizon_det]
  unfold sPar pPar
  ring_nf
  simp [Complex.I_sq] <;>ring

theorem actual_horizon_nonzero {b:ℂ}{c:ℂ→ℂ}(hb:b^2=1/3)
    (cb:c 0=b)(hc:ContinuousAt c 0):
    ∀ᶠ q in 𝓝[≠] (0:ℂ),(recoverMatrix 1 (sPar (c q) q) (pPar q)).det≠0:=by
  have bn:b≠0:=by intro z;rw [z] at hb;norm_num at hb
  have C:ContinuousAt (fun q:ℂ=>-4*q-6*I*c q) 0:=by fun_prop
  have D:ContinuousAt (fun q:ℂ=>3*(c q)^2-2) 0:=by fun_prop
  have N:(-4*(0:ℂ)-6*I*c 0)≠0:=by simp [cb,bn]
  have P:3*(c 0)^2-2≠0:=by rw [cb,hb];norm_num
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (C.eventually_ne N),
    nhdsWithin_le_nhds (D.eventually_ne P)] with q nq h k
  have qn:q≠0:=nq
  rw [horizon_det_acoustic]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero qn h)) (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ qn)) k)

theorem actual_evans_branch_regular_det {b:ℂ}(hb:b^2=1/3):
    ∃ c:ℂ→ℂ,c 0=b∧HasDerivAt c (-I/3) 0∧
      ∀ᶠ q in 𝓝[≠] (0:ℂ),evans (c q) q=0∧
        (recoverMatrix 1 (sPar (c q) q) (pPar q)).det≠0:=by
  obtain ⟨c,cb,cd,root,_⟩:=sound_branch hb
  refine ⟨c,cb,cd,?_⟩
  filter_upwards [nhdsWithin_le_nhds root,actual_horizon_nonzero hb cb cd.continuousAt] with q h d
  -- The existing local acoustic branch returns a true inhomogeneous Evans zero.
  exact ⟨h.2.1,d⟩

attribute [local irreducible] recoverMatrix
set_option maxHeartbeats 500000 in
theorem recovery_det_on_horizon_neighborhood {s p:ℂ}
    (hn:(recoverMatrix 1 s p).det≠0):
    ∃ δ:ℝ,0<δ∧∀r∈Icc (1:ℝ) (1+δ),(recoverMatrix r s p).det≠0:=by
  have C:ContinuousAt (fun r:ℝ=>(recoverMatrix r s p).det) 1:=by
    have P:ContinuousAt (fun r:ℝ=>-3*p^4*(r:ℂ)^4+p^4+3*p^2*s^2*(r:ℂ)^4-
        15*p^2*s*(r:ℂ)^5+9*p^2*s*(r:ℂ)+9*s^3*(r:ℂ)^5) 1:=by fun_prop
    apply P.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with r rp
    exact actual_recovery_det (Complex.ofReal_ne_zero.mpr rp.ne') s p
  have E:=C.eventually_ne hn
  obtain ⟨δ,dp,hδ⟩:=Metric.mem_nhds_iff.mp E
  refine ⟨δ/2,by positivity,?_⟩
  intro r hr
  apply hδ
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
  linarith [hr.2]

#print axioms actual_horizon_nonzero
#print axioms actual_evans_branch_regular_det
#print axioms recovery_det_on_horizon_neighborhood
end AdS5CFT4.Gauge.BulkSound.EF
