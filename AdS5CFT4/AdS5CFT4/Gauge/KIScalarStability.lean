import AdS5CFT4.Gauge.KIScalarBoundary
import AdS5CFT4.Gauge.MarginalFGRadial
/-! Scalar graviton mode stability with *physical zero metric source*
and incoming EF regularity, at m=k²>2 in the r_h=L=1 chart.
A mode's controlled Frobenius expansion is an explicit boundary
hypothesis. No assertion about all k, full Einstein PDE stability,
all QNM completeness, or the unrecomputed KI gauge reconstruction. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIScalar
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral (black bpos)
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped (workC)
open scoped Topology
theorem actual_log_power {R:ℝ→ℂ}{A B:ℂ}
    (F:Tendsto (fun u:ℝ=>R u-B*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 A)):
    Tendsto (fun u:ℝ=>(u:ℂ)^2*R u) (𝓝[>] 0) (𝓝 0):=by
  have P:Tendsto (fun u:ℝ=>(u:ℂ)^2) (𝓝[>] 0) (𝓝 0):=by
    have G:ContinuousAt (fun u:ℝ=>(u:ℂ)^2) 0:=by fun_prop
    simpa using G.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have L:Tendsto (fun u:ℝ=>(u:ℂ)^2*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      AdS5CFT4.Gauge.MarginalFG.z2_log_zero
  have Q:=(P.mul F).add (L.const_mul B)
  simp only [zero_mul,mul_zero,add_zero] at Q
  apply Q.congr
  intro u;ring
def metricSource(m:ℝ)(q:ℂ)(R DR:ℝ→ℂ)(u:ℝ):ℂ:=
  sourceOriginal m (Complex.I*q) u ((Real.sqrt u:ℂ)*R u)
    (R u/(2*(Real.sqrt u:ℂ))+(Real.sqrt u:ℂ)*DR u)
theorem actual_physical_log_condition {m:ℝ}(hm:0<m)(q:ℂ){R DR:ℝ→ℂ}{A B:ℂ}
    (F:Tendsto (fun u:ℝ=>R u-B*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 A))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] (0:ℝ)) (𝓝 B))
    (S:Tendsto (metricSource m q R DR) (𝓝[>] 0) (𝓝 0)):B=0:=by
  have T:Tendsto (sourceReduced m (Complex.I*q) R DR) (𝓝[>] 0) (𝓝 0):=by
    apply S.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact actual_master_source hm (show 0<u from hu) (Complex.I*q) (R u) (DR u)
  exact actual_no_log_source hm (Complex.I*q) (actual_log_power F) D T
theorem no_growing_KI {m:ℝ}(hm:2<m){q:ℂ}(hq:0<q.re){R DR:ℝ→ℂ}{A B Qh Dh:ℂ}
    (O:Original m q (UVfield m R) (UVderiv m R DR))
    (F:Tendsto (fun u:ℝ=>R u-B*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 A))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] (0:ℝ)) (𝓝 B))
    (S:Tendsto (metricSource m q R DR) (𝓝[>] 0) (𝓝 0))
    (Q:Tendsto (EFfield q (UVfield m R)) (𝓝[<] 1) (𝓝 Qh))
    (P:Tendsto (EFderiv m q (UVfield m R) (UVderiv m R DR)) (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(Real.sqrt u:ℂ)*R u=0:=by
  have M:0<m:=by linarith
  have B0:=actual_physical_log_condition M q F D S
  rw [B0] at F D
  simp only [zero_mul,sub_zero] at F
  have V:=AdS5CFT4.Gauge.MaxwellStatic.General.no_growth hq (actual_canonical M O)
    (fun u hu=>one_div_pos.mpr (mul_pos (bpos ⟨hu.1.le,hu.2⟩) (weight_pos M hu.1)))
    (fun u hu=>div_pos (weight_pos M hu.1) (bpos ⟨hu.1.le,hu.2⟩))
    (fun u hu=>mul_nonneg (div_nonneg (weight_pos M hu.1).le (bpos ⟨hu.1.le,hu.2⟩).le)
      (actual_positive_potential hm hu).le)
    (actual_UV_work M F D) (actual_IR_work M hq Q P)
  intro u hu
  have U:UVfield m R u=0:=congrArg Prod.fst (V u hu)
  rw [←actual_original_UV M R]
  unfold originalField
  rw [U,mul_zero]
#print axioms actual_physical_log_condition
#print axioms no_growing_KI
end AdS5CFT4.Gauge.KIScalar
