import AdS5CFT4.Gauge.CoulombDiskBrokenKinetic
/-! At a diagonal scalar wall with fixed boundary spatial polarization,
DT_z is diagonal and DT_y is off-diagonal. Their actual inverse-weighted
trace vanishes, so the potentially linear off-diagonal metric source
from the scalar kinetic term vanishes as well. The homogeneous
scalar-sector test action along the y-direction is even in vector
amplitude for arbitrary nonlinear scalar matrix test T (d_y T=0);
this checks absence of its linear source, not a generic BVP. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskBroken
open Matrix Real
open AdS5CFT4.Gauge.SO6
open AdS5CFT4.Moduli.RGWall.Disk.CB (eig T)
def mixedTrace(T P Q:Mat):ℝ:=(T⁻¹*P*T⁻¹*Q).trace
theorem actual_offdiag_trace(v d:EigenSix)(hn:∀i,v i≠0)(Q:Mat)(h:∀i,Q i i=0):
    mixedTrace (diagonal v) (diagonal d) Q=0:=by
  unfold mixedTrace
  rw [diag_inverse v hn,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.diagonal_mul,h,mul_zero,Finset.sum_const_zero]
theorem actual_scalar_stress_cross {x:ℝ}(hx:0<x)(i j:Fin 6)(hij:i≠j)(g b:ℝ)(d:EigenSix):
    mixedTrace (T x) (diagonal d) (cov g (plane i j b) (T x) 0)=0:=by
  unfold T
  rw [true_plane_cov (eig x) i j hij]
  apply actual_offdiag_trace _ _ (fun i=>(CoulombDiskCurrent.eig_positive hx i).ne')
  intro r
  by_cases hr:r=i <;>by_cases hs:r=j <;>simp [pairField,hr,hs] at * <;>omega
theorem original_Dy_scaling(T A:Mat)(g ε:ℝ):
    scalarDensity T (cov g (ε•A) T 0)=ε^2*scalarDensity T (cov g A T 0):=by
  have E:cov g (ε•A) T 0=ε•cov g A T 0:=by
    unfold cov bracket
    rw [zero_add,zero_add,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,smul_comm]
  rw [E]
  unfold scalarDensity quadratic
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  ring
theorem actual_Dy_first_variation(T A:Mat)(g:ℝ):
    HasDerivAt (fun ε:ℝ=>scalarDensity T (cov g (ε•A) T 0)) 0 0:=by
  have E:(fun ε:ℝ=>scalarDensity T (cov g (ε•A) T 0))=(fun ε=>ε^2*scalarDensity T (cov g A T 0)):=funext (original_Dy_scaling T A g)
  rw [E]
  simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (scalarDensity T (cov g A T 0)))
theorem original_F_scaling(T F:Mat)(ε:ℝ):
    gaugeDensity T (ε•F)=ε^2*gaugeDensity T F:=by
  unfold gaugeDensity quadratic
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  ring
theorem actual_F_first_variation(T F:Mat):
    HasDerivAt (fun ε:ℝ=>gaugeDensity T (ε•F)) 0 0:=by
  rw [show (fun ε:ℝ=>gaugeDensity T (ε•F))=(fun ε=>ε^2*gaugeDensity T F) from funext (original_F_scaling T F)]
  simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (gaugeDensity T F))
/-- Actual common transverse polarization F only has index 2; thus every
linearized F wedge F component vanishes even before its quadratic order. -/
def wedgeComponent (F:Fin 5→Fin 5→ℝ)(i j k l:Fin 5):ℝ:=
    F i j*F k l-F i k*F j l+F i l*F j k
theorem actual_wedge_zero(F:Fin 5→Fin 5→ℝ)(h:∀i j,i≠2→j≠2→F i j=0)
    (i j k l:Fin 5)(ij:i≠j)(ik:i≠k)(il:i≠l)(jk:j≠k)(jl:j≠l)(kl:k≠l):
    wedgeComponent F i j k l=0:=by
  unfold wedgeComponent
  by_cases I:i=2 <;>by_cases J:j=2 <;>by_cases K:k=2 <;>by_cases L:l=2
  all_goals first | (exfalso;omega) | (simp [h, I,J,K,L])
#print axioms actual_scalar_stress_cross
#print axioms actual_Dy_first_variation
#print axioms actual_F_first_variation
#print axioms actual_wedge_zero
end AdS5CFT4.Gauge.CoulombDiskBroken
