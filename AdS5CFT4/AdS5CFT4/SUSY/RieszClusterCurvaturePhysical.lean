import AdS5CFT4.SUSY.RieszClusterCurvatureJet
import AdS5CFT4.SUSY.RieszSpectralResponse
/-! Two genuine real marginal directions on the same finite physical CFT
packet. The derivative normalization is the actual cylinder insertion
−2π² C in each direction. No individual state gauge or internal spectral
gap is required; only a common isolated contour at the base point. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def marginalTangent(H C:Mat J)(c:ℂ)(r:ℝ):Mat J:=
  (-(2*Real.pi^2):ℝ) • response H C H c r

def marginalCurvature(H Cx Cy:Mat J)(c:ℂ)(r:ℝ):Mat J:=
  clusterCurvature (projector H c r) (marginalTangent H Cx c r) (marginalTangent H Cy c r)

theorem actual_marginal_tangent_jet(H:ℝ→Mat J)(hH:∀t,(H t).IsHermitian)
    (t:ℝ)(C:Mat J)(dH:HasDerivAt H ((-(2*Real.pi^2):ℝ) • C) t)
    (c:ℂ)(r:ℝ)(hr:0<r)(G:contourFree (H t) c r):
    let P:=projector (H t) c r
    let D:=marginalTangent (H t) C c r
    HasDerivAt (fun s=>projector (H s) c r) D t ∧
      D*P+P*D=D ∧ star D=D ∧ P*D*P=0:=by
  dsimp only
  have V:=dH.continuousAt.tendsto.eventually ((free_open c r).mem_nhds G)
  have I:∀ᶠ s in 𝓝 t,projector (H s) c r*projector (H s) c r=projector (H s) c r:=
    V.mono fun s v=>actual_idempotent (hH s) c r hr ((physical_contour_free_iff (hH s) c r).mp v)
  have S:∀ᶠ s in 𝓝 t,star (projector (H s) c r)=projector (H s) c r:=
    V.mono fun s v=>actual_selfadjoint (hH s) c r hr ((physical_contour_free_iff (hH s) c r).mp v)
  have M:=actual_marginal_projector H t C dH c r hr.le G
  obtain ⟨A,B⟩:=actual_projector_tangents _ _ _ M I S
  exact ⟨M,A,B,projector_tangent _ _ I.self_of_nhds A⟩

theorem actual_physical_cluster_curvature(H:ℝ→ℝ→Mat J)(hH:∀x y,(H x y).IsHermitian)
    (Cx Cy:Mat J)
    (dHx:HasDerivAt (fun x=>H x 0) ((-(2*Real.pi^2):ℝ) • Cx) 0)
    (dHy:HasDerivAt (fun y=>H 0 y) ((-(2*Real.pi^2):ℝ) • Cy) 0)
    (c:ℂ)(r:ℝ)(hr:0<r)(G:contourFree (H 0 0) c r)
    (s:ClusterSectionJet J)
    (Sx:∀ᶠ x in 𝓝 0,projector (H x 0) c r*s.state x 0=s.state x 0)
    (Sy:∀ᶠ y in 𝓝 0,projector (H 0 y) c r*s.state 0 y=s.state 0 y):
    let P:=fun x y=>projector (H x y) c r
    let DX:=marginalTangent (H 0 0) Cx c r*s.dy 0+P 0 0*s.mixed
    let DY:=marginalTangent (H 0 0) Cy c r*s.dx 0+P 0 0*s.mixed
    HasDerivAt (fun x=>P x 0*s.dy x) DX 0 ∧
    HasDerivAt (fun y=>P 0 y*s.dx y) DY 0 ∧
    P 0 0*DX-P 0 0*DY=marginalCurvature (H 0 0) Cx Cy c r*s.state 0 0 ∧
    star (marginalCurvature (H 0 0) Cx Cy c r)= -marginalCurvature (H 0 0) Cx Cy c r:=by
  dsimp only
  obtain ⟨X,Tx,SX,ZX⟩:=actual_marginal_tangent_jet (fun x=>H x 0) (fun x=>hH x 0) 0 Cx dHx c r hr G
  obtain ⟨Y,Ty,SY,ZY⟩:=actual_marginal_tangent_jet (fun y=>H 0 y) (hH 0) 0 Cy dHy c r hr G
  have F:∀i,((hH 0 0).eigenvalues i:ℂ)∉sphere c r:= (physical_contour_free_iff (hH 0 0) c r).mp G
  have I:=actual_idempotent (hH 0 0) c r hr F
  have S:=actual_selfadjoint (hH 0 0) c r hr F
  obtain ⟨DX,DY,R⟩:=actual_projected_commutator (fun x y=>projector (H x y) c r) _ _ X Y I ZX ZY s Sx Sy
  exact ⟨DX,DY,R,curvature_antiHermitian _ _ _ S SX SY⟩

#print axioms actual_marginal_tangent_jet
#print axioms actual_physical_cluster_curvature
end AdS5CFT4.SUSY.Riesz
