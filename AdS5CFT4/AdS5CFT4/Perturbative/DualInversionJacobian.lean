import AdS5CFT4.Perturbative.DualMHVWeight
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! # Bosonic endpoint linearization and the actual exterior weight.
The open endpoint map sends the genuine total dual momentum P to
A⁻¹−(A−P)⁻¹. Derive its directional differential on the non-null patch
and the corresponding four complex coordinate determinant; this is not
a claim about singular real Lorentzian distributions or loop integrals.
The usual formal reciprocal momentum-delta Jacobian then cancels the
independently derived exterior δ⁸ endpoint determinant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix Module Finset Filter
open scoped Matrix Topology Kronecker
def endpoint (A P:Mat):Mat:=A⁻¹-(A-P)⁻¹
def linearEndpoint (A U:Mat):Mat:= -(A⁻¹*U*A⁻¹)
theorem continuous_adjugate:Continuous (fun M:Mat=>M.adjugate):=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  rw [show (fun M:Mat=>M.adjugate i j)=fun M=>!![M 1 1,-M 0 1;-M 1 0,M 0 0] i j by
    funext M;rw [Matrix.adjugate_fin_two]]
  fin_cases i <;>fin_cases j <;>simp <;>fun_prop
theorem continuous_matrix_det:Continuous (fun M:Mat=>M.det):=by
  simp_rw [Matrix.det_fin_two]
  fun_prop
theorem inverse_at {A:Mat} (H:A.det≠0):ContinuousAt (fun M:Mat=>M⁻¹) A:=by
  have D:ContinuousAt (fun M:Mat=>M.det) A:=continuous_matrix_det.continuousAt
  have E:=D.inv₀ H
  have F:=E.smul (continuous_adjugate.continuousAt (x:=A))
  change ContinuousAt (fun M:Mat=>(M.det)⁻¹•M.adjugate) A at F
  simpa only [Matrix.inv_def,Ring.inverse_eq_inv] using F
theorem actual_endpoint_direction {A:Mat} (H:A.det≠0) (U:Mat):
    Tendsto (fun ε:ℂ=>ε⁻¹•endpoint A (ε•U)) (𝓝[≠] (0:ℂ)) (𝓝 (linearEndpoint A U)):=by
  have B:Continuous (fun ε:ℂ=>A-ε•U):=continuous_const.sub (continuous_id.smul continuous_const)
  have L:Tendsto (fun ε:ℂ=>A-ε•U) (𝓝[≠] (0:ℂ)) (𝓝 A):=by
    have C:Tendsto (fun ε:ℂ=>A-ε•U) (𝓝[≠] (0:ℂ)) (𝓝 (A-(0:ℂ)•U)):=
      B.continuousAt (x:=0).tendsto.mono_left nhdsWithin_le_nhds
    simpa using C
  have DT:Tendsto (fun M:Mat=>M.det) (𝓝 A) (𝓝 A.det):=continuous_matrix_det.continuousAt.tendsto
  have D:∀ᶠ ε:ℂ in 𝓝[≠] (0:ℂ),(A-ε•U).det≠0:=
    (DT.comp L).eventually (isOpen_compl_singleton.mem_nhds H)
  have I:Tendsto (fun ε:ℂ=>(A-ε•U)⁻¹) (𝓝[≠] (0:ℂ)) (𝓝 A⁻¹):=
    (inverse_at H).tendsto.comp L
  have E:= (tendsto_const_nhds (x:=A⁻¹*U)).mul I |>.neg
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,D] with ε Z D
  have N:ε≠0:=Z
  unfold endpoint
  rw [inverse_difference A (A-ε•U) H D,show A-(A-ε•U)=ε•U by abel]
  rw [Matrix.mul_smul,Matrix.smul_mul,←smul_neg,smul_smul,inv_mul_cancel₀ N,one_smul]
def jacobian (A:Mat):Matrix (Fin 2×Fin 2) (Fin 2×Fin 2) ℂ:=
    fun i j=> -(A⁻¹ i.1 j.1 * A⁻¹ j.2 i.2)
theorem jacobian_read (A U:Mat) (i:Fin 2×Fin 2):
    (jacobian A *ᵥ (fun j:Fin 2×Fin 2=>U j.1 j.2)) i=(linearEndpoint A U) i.1 i.2:=by
  rcases i with ⟨a,b⟩
  simp [jacobian,linearEndpoint,Matrix.mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two] <;>ring
theorem actual_jacobian_det (A:Mat):
    (jacobian A).det=(A.det⁻¹)^4:=by
  have E:jacobian A= -(A⁻¹ ⊗ₖ (A⁻¹)ᵀ):=by ext i j;rfl
  rw [E,Matrix.det_neg,Matrix.det_kronecker,Matrix.det_transpose,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  simp
  ring
/-- A bookkeeping identity for the regular formal superamplitude
density, conditional on the ordinary reciprocal momentum delta
Jacobian rule. We do not assert that the divergent on-shell
distribution exists as a regular function. -/
theorem regular_density_weight {n:ℕ} (N:0<n) (u v:Fin n→AdS5CFT4.SUSY.Weyl) (base:Mat)
    (P:∀α d,AdS5CFT4.SUSY.Ward.totalP u v α d=0)
    (θ₀:Fin 2→Fin 4→AdS5CFT4.SUSY.Ward.LegVector n)
    (H:∀i≤n,((fromWard N u v base P).x i).det≠0)
    (A:cyclicAngle (fromWard N u v base P)≠0):
    ((jacobian base).det)⁻¹•
      (PT (inversePolygon (fromWard N u v base P) H)•
      ExteriorAlgebra.ιMulti ℂ 8 (invertedQFactors N u v base P θ₀ H))=
      vertexWeight (fromWard N u v base P)•
        (PT (fromWard N u v base P)•AdS5CFT4.SUSY.Ward.delta8 u):=by
  have B:base.det≠0:=by
    have E:=H 0 (Nat.zero_le n)
    change (vertices base (extend N u) (extend N v) 0).det≠0 at E
    rw [vertex_zero] at E
    exact E
  rw [actual_jacobian_det,actual_inverted_delta8,true_PT_inversion _ H A]
  simp only [smul_smul]
  apply congrArg (fun x:ℂ=>x•AdS5CFT4.SUSY.Ward.delta8 u)
  field_simp [B] <;>ring
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.actual_endpoint_direction
#print axioms AdS5CFT4.Perturbative.Dual.regular_density_weight
