import AdS5CFT4.Moduli.D3ProbeGeneralDet
import AdS5CFT4.Moduli.D3ClusterProbeGeometry

/-! Exact positive-branch low-derivative limit of the original D3
rank-six scalar DBI density including supersymmetric RR static term.
The full Lorentz-contracted fourth-order tensor is derived, not assumed.
No positivity claim for all large or null-gradient motions. -/
noncomputable section
set_option maxHeartbeats 500000
namespace AdS5CFT4.Moduli.ProbeGrad
open Matrix Filter Set
open scoped Topology

def detPoly(a b c d s:ℝ):ℝ:=1+a*s^2+b*s^4+c*s^6+d*s^8

private theorem poly_sqrt_quartic(a b c d:ℝ):
    Tendsto (fun s:ℝ=>(1-Real.sqrt (detPoly a b c d s)+a*s^2/2)/s^4)
      (𝓝[≠]0) (𝓝 (a^2/8-b/2)):=by
  let R(s:ℝ):ℝ:=1+a*s^2/2+Real.sqrt (detPoly a b c d s)
  let g(s:ℝ):ℝ:=(a^2/4-b-c*s^2-d*s^4)/R s
  have R0:R 0=2:=by simp [R,detPoly] <;> norm_num
  have hpoly:Continuous (detPoly a b c d):=by unfold detPoly;fun_prop
  have nct:Continuous (fun s:ℝ=>a^2/4-b-c*s^2-d*s^4):=by fun_prop
  have Rct:Continuous R:=by
    change Continuous (fun s:ℝ=>1+a*s^2/2+Real.sqrt (detPoly a b c d s))
    exact (show Continuous (fun s:ℝ=>1+a*s^2/2) by fun_prop).add (Real.continuous_sqrt.comp hpoly)
  have cg:ContinuousAt g 0:=nct.continuousAt.div Rct.continuousAt (by rw [R0];norm_num)
  have G0:g 0=a^2/8-b/2:=by
    unfold g
    rw [R0]
    norm_num
    <;>ring
  have polypos:∀ᶠs in 𝓝 (0:ℝ),0<detPoly a b c d s:=
    hpoly.continuousAt
      (Ioi_mem_nhds (by norm_num [detPoly]:0<detPoly a b c d 0))
  have Rpos:∀ᶠs in 𝓝 (0:ℝ),0<R s:=
    Rct.continuousAt
      (Ioi_mem_nhds (by rw [R0];norm_num : 0<R 0))
  have Rnz:=Rpos.mono (fun s h=>h.ne')
  rw [←G0]
  apply cg.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,polypos.filter_mono nhdsWithin_le_nhds,
      Rnz.filter_mono nhdsWithin_le_nhds] with s sn pp rn
  have sn':s≠0:=sn
  have S:=Real.sq_sqrt pp.le
  have E:(1-Real.sqrt (detPoly a b c d s)+a*s^2/2)*R s=
      (a^2/4-b-c*s^2-d*s^4)*s^4:=by
    unfold R
    calc
      _=(1+a*s^2/2)^2-(Real.sqrt (detPoly a b c d s))^2:=by ring
      _ = _ :=by rw [S];unfold detPoly;ring
  unfold g
  field_simp [sn',rn]
  linarith [E]

def gradLagrangian(T H s:ℝ)(p:Grad):ℝ:=
    T*(H⁻¹-Real.sqrt (-(actualMetric H s p).det))

theorem actual_grad_lag {H:ℝ}(Hp:0<H)(T s:ℝ)(p:Grad):
    gradLagrangian T H s p=T/H*(1-Real.sqrt (detPoly
       (H*(gradMixed p).trace)
       (H^2*((gradMixed p).trace^2-(gradMixed p*gradMixed p).trace)/2)
       (H^3*principalCubic (gradMixed p))
       (H^4*(gradMixed p).det) s)):=by
  rw [gradLagrangian,actual_metric_det Hp,exact_det_grad_polynomial,
    Real.sqrt_div' _ (sq_nonneg H),Real.sqrt_sq Hp.le]
  have E:detPoly (H*(gradMixed p).trace)
       (H^2*((gradMixed p).trace^2-(gradMixed p*gradMixed p).trace)/2)
       (H^3*principalCubic (gradMixed p))
       (H^4*(gradMixed p).det) s=
       1+(H*s^2)*(gradMixed p).trace+(H*s^2)^2*((gradMixed p).trace^2-(gradMixed p*gradMixed p).trace)/2+
       (H*s^2)^3*principalCubic (gradMixed p)+(H*s^2)^4*(gradMixed p).det:=by
    unfold detPoly;ring
  rw [E];field_simp <;>ring

def quarticInvariant(p:Grad):ℝ:=2*(gradMixed p*gradMixed p).trace-(gradMixed p).trace^2

theorem arbitrary_gradient_quartic {H:ℝ}(Hp:0<H)(T:ℝ)(p:Grad):
    Tendsto (fun s:ℝ=>(gradLagrangian T H s p+T*(gradMixed p).trace*s^2/2)/s^4)
      (𝓝[≠]0) (𝓝 (T*H*quarticInvariant p/8)):=by
  have L:=(poly_sqrt_quartic (H*(gradMixed p).trace)
       (H^2*((gradMixed p).trace^2-(gradMixed p*gradMixed p).trace)/2)
       (H^3*principalCubic (gradMixed p)) (H^4*(gradMixed p).det)).const_mul (T/H)
  convert L using 2
  · rw [actual_grad_lag Hp]
    field_simp [Hp.ne'] <;>ring
  · unfold quarticInvariant
    field_simp [Hp.ne'] <;>ring

theorem interacting_gradient_quartic {H:ℝ}(Hp:0<H)(T:ℝ)(p:Grad):
    Tendsto (fun s:ℝ=>(gradLagrangian T H s p-gradLagrangian T 1 s p)/s^4)
      (𝓝[≠]0) (𝓝 (T*(H-1)*quarticInvariant p/8)):=by
  have L:=(arbitrary_gradient_quartic Hp T p).sub (arbitrary_gradient_quartic zero_lt_one T p)
  convert L using 2
  · ring
  · ring

#print axioms actual_grad_lag
#print axioms arbitrary_gradient_quartic
#print axioms interacting_gradient_quartic
end AdS5CFT4.Moduli.ProbeGrad
