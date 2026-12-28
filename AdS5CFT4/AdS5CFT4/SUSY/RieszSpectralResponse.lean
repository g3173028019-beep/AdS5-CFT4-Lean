import AdS5CFT4.SUSY.RieszPathDerivative
/-! Exact original spectral-coordinate response of the isolated projector.
The genuine marginal source only connects an included energy with an
excluded energy; no singular denominator appears inside a degenerate
cluster. Both equal energies and different energies on the same side
of the contour give zero by the actual complex contour integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def clusterKernel(c x y:ℂ)(r:ℝ):ℂ:=
  if x=y then 0 else (indicator c x r-indicator c y r)/(x-y)

lemma literal_clusterKernel(c x y:ℂ)(r:ℝ)(hr:0<r)
    (hx:x∉sphere c r)(hy:y∉sphere c r):
    normalizer*(∮z in C(c,r),(z-x)⁻¹*(z-y)⁻¹)=clusterKernel c x y r:=by
  unfold clusterKernel
  split_ifs with E
  · subst y;rw [literal_double_same,mul_zero]
  · exact literal_double_distinct c x y r hr hx hy E

lemma actual_rotated_response_kernel{H:Mat J}(h:H.IsHermitian)(D:Mat J)(z:ℂ)
    (G:∀i,z≠(h.eigenvalues i:ℂ))(i j:J):
    rotate h (resolvent H z*D*resolvent H z) i j=
      rotate h D i j*((z-(h.eigenvalues i:ℂ))⁻¹*(z-(h.eigenvalues j:ℂ))⁻¹):=by
  have F:rotate h (resolvent H z*D*resolvent H z)=
      diagonal (fun i=>(z-(h.eigenvalues i:ℂ))⁻¹)*rotate h D*
      diagonal (fun i=>(z-(h.eigenvalues i:ℂ))⁻¹):=by
    rw [rotate_mul,rotate_mul,actual_resolvent h z G]
  rw [F,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

theorem actual_response_entry{H:Mat J}(h:H.IsHermitian)(D:Mat J)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r)(i j:J):
    rotate h (response H D H c r) i j=
      rotate h D i j*clusterKernel c (h.eigenvalues i) (h.eigenvalues j) r:=by
  have GH:=physical_circle_free h c r G
  have CI:=response_integrable H D H c r hr.le GH GH
  have L:=contour_linear (rotatedEntryCLM h i j) (fun z=>resolvent H z*D*resolvent H z) c r CI
  change rotate h (∮z in C(c,r),resolvent H z*D*resolvent H z) i j=
      ∮z in C(c,r),rotate h (resolvent H z*D*resolvent H z) i j at L
  rw [response,rotate_smul,Matrix.smul_apply]
  change normalizer * rotate h (∮z in C(c,r),resolvent H z*D*resolvent H z) i j=_
  rw [L]
  have E:(∮z in C(c,r),rotate h (resolvent H z*D*resolvent H z) i j)=
      rotate h D i j*(∮z in C(c,r),(z-(h.eigenvalues i:ℂ))⁻¹*(z-(h.eigenvalues j:ℂ))⁻¹):=by
    rw [←circleIntegral.integral_const_mul]
    apply circleIntegral.integral_congr hr.le
    intro z hz
    exact actual_rotated_response_kernel h D z (fun k E=>G k (E ▸ hz)) i j
  rw [E,←literal_clusterKernel c _ _ r hr (G i) (G j)]
  ring

lemma same_side_zero(c x y:ℂ)(r:ℝ)(G:indicator c x r=indicator c y r):
    clusterKernel c x y r=0:=by
  unfold clusterKernel
  split_ifs <;> simp_all

theorem actual_intraCluster_zero{H:Mat J}(h:H.IsHermitian)(D:Mat J)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r)(i j:J)
    (S:indicator c (h.eigenvalues i) r=indicator c (h.eigenvalues j) r):
    rotate h (response H D H c r) i j=0:=by
  rw [actual_response_entry h D c r hr G,same_side_zero c _ _ r S,mul_zero]

#print axioms actual_response_entry
#print axioms actual_intraCluster_zero
end AdS5CFT4.SUSY.Riesz
