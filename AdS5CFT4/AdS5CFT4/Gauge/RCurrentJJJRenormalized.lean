import AdS5CFT4.Gauge.RCurrentJJJRadial
/-! UV renormalization of the original longitudinal JJJ Witten
coefficient. The local counterterm is the actual non-Abelian boundary
F² cubic, evaluated on the literal cutoff profiles, not an assigned
difference of two-point functions. The fixed finite scheme is the
same as the independently checked transverse Maxwell kernel. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix Real Filter Set
open scoped BigOperators Topology
open AdS5CFT4.Protected.BoundaryPhoton

def intrinsicCubic(p e q f:Vec)(v w:ℝ)(Z X Y:MatC):ℂ:=
  ∑i:Fin 4,∑j:Fin 4,mixedEight (fun s t u=>euclideanYM
    (curvature (combine (gaugeAmp (incoming p q) Z) (transAmp e v X) (transAmp f w Y) s t u)
      (combinePart (gaugePart (incoming p q) Z) (transPart p e v 0 X) (transPart q f w 0 Y) s t u)
      i.succ j.succ))
theorem actual_intrinsic_cubic(p e q f:Vec)(v w:ℝ)(Z X Y:MatC):
    intrinsicCubic p e q f v w Z X Y=summedCubic p e q f v 0 w 0 Z X Y:=by
  unfold intrinsicCubic summedCubic
  symm
  apply spatial_reduce
  · intro i
    rw [actual_Fourier_cubic,cross_radial_left,cross_radial_left]
    simp
  · intro i
    rw [actual_Fourier_cubic,cross_radial_right,cross_radial_right]
    simp

def counterVertex(C μ ε qb qc:ℝ)(p e q f:Vec)(Z X Y:MatC):ℂ:=
  (counter C μ ε:ℂ)*intrinsicCubic p e q f (profile qb ε) (profile qc ε) Z X Y
def renormalizedWard(C μ ε qb qc:ℝ)(p e q f:Vec)(Z X Y:MatC):ℂ:=
  bareWard C ε qb qc e f X Y Z+counterVertex C μ ε qb qc p e q f Z X Y

def mixedKernel(C μ qb qc z:ℝ):ℝ:=
  qc^2*profile qb z*(bareKernel C qc z+profile qc z*counter C μ z)-
  qb^2*profile qc z*(bareKernel C qb z+profile qb z*counter C μ z)

/-- The counterterm is on the true intrinsic non-Abelian curvature of
the cutoff boundary profiles. In particular, neither cutoff profile
was replaced by one next to a logarithmically divergent response. -/
theorem actual_renormalized_identity(C μ:ℝ){ε qb qc:ℝ}
    (he:0<ε)(hb:0<qb)(hc:0<qc)
    (p e q f:Vec)(Z X Y:MatC)(hp:dot p e=0)(hq:dot q f=0)
    (dp:dot p p=qb^2)(dq:dot q q=qc^2):
    renormalizedWard C μ ε qb qc p e q f Z X Y=
      colorFactor X Y Z*((dot e f*mixedKernel C μ qb qc ε:ℝ):ℂ):=by
  unfold renormalizedWard counterVertex bareWard
  rw [actual_intrinsic_cubic,actual_longitudinal_vertex p e q f _ _ _ _ Z X Y hp hq,dp,dq]
  unfold mixedKernel bareKernel wronskian
  push_cast
  have P:(qb:ℂ)≠0:=by exact_mod_cast hb.ne'
  have Q:(qc:ℂ)≠0:=by exact_mod_cast hc.ne'
  have Z0:(ε:ℂ)≠0:=by exact_mod_cast he.ne'
  field_simp [P,Q,Z0]
  <;>ring

theorem actual_mixed_unit_limit(C μ q:ℝ)(hμ:0<μ)(hq:0<q):
    Tendsto (fun z:ℝ=>bareKernel C q z+profile q z*counter C μ z) (𝓝[>] 0)
      (𝓝 (C*log (μ/q))):=by
  have H:=(actual_unit_renormalized C μ q hμ hq).add (actual_counter_loss C μ q hμ hq)
  have J:Tendsto (fun z=>unitRenorm C μ q z+(profile q z-1)*counter C μ z)
      (𝓝[>] 0) (𝓝 (C*log (μ/q))):=by simpa using H
  apply J.congr'
  exact Eventually.of_forall fun z=>by unfold unitRenorm;ring

theorem actual_mixed_kernel_limit(C μ qb qc:ℝ)(hμ:0<μ)(hb:0<qb)(hc:0<qc):
    Tendsto (mixedKernel C μ qb qc) (𝓝[>] 0)
      (𝓝 (qc^2*C*log (μ/qc)-qb^2*C*log (μ/qb))):=by
  have A:=(actual_unit_boundary hb).mul (actual_mixed_unit_limit C μ qc hμ hc)
  have B:=(actual_unit_boundary hc).mul (actual_mixed_unit_limit C μ qb hμ hb)
  have H:=(A.const_mul (qc^2)).sub (B.const_mul (qb^2))
  unfold mixedKernel
  simpa [mul_assoc] using H

/-- Genuine contracted longitudinal three-current Ward relation in the
same fixed subtraction scheme as the true two-current function.
The nonlocal logarithm difference and any common local counterterm
transform together; the polynomial contact piece is scheme dependent.
No statement about the two transversely unconstrained tensor structures. -/
theorem actual_renormalized_Ward(C μ qb qc:ℝ)(hμ:0<μ)(hb:0<qb)(hc:0<qc)
    (p e q f:Vec)(Z X Y:MatC)(hp:dot p e=0)(hq:dot q f=0)
    (dp:dot p p=qb^2)(dq:dot q q=qc^2):
    Tendsto (fun ε=>renormalizedWard C μ ε qb qc p e q f Z X Y) (𝓝[>] 0)
      (𝓝 (colorFactor X Y Z*((dot e f*(qc^2*C*log (μ/qc)-qb^2*C*log (μ/qb)):ℝ):ℂ))):=by
  have H:=((actual_mixed_kernel_limit C μ qb qc hμ hb hc).const_mul (dot e f)).ofReal.const_mul
    (colorFactor X Y Z)
  have M:Tendsto (fun ε=>colorFactor X Y Z*((dot e f*mixedKernel C μ qb qc ε:ℝ):ℂ))
      (𝓝[>] 0) (𝓝 (colorFactor X Y Z*((dot e f*(qc^2*C*log (μ/qc)-qb^2*C*log (μ/qb)):ℝ):ℂ))):=by
    simpa using H
  apply M.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε he using
    (actual_renormalized_identity C μ he hb hc p e q f Z X Y hp hq dp dq).symm
#print axioms actual_intrinsic_cubic
#print axioms actual_renormalized_identity
#print axioms actual_renormalized_Ward
end AdS5CFT4.Gauge.RCurrentJJJ
