import AdS5CFT4.Gauge.KKNonlinearTPrincipal
/-! The actual full coordinate metric from Eq.(1) depends on the
external metric in precisely its exterior block. This equality
binds the embedded second external jets of the principal proof
to the original ten-dimensional metric, even for a nonzero
off-diagonal SO(6) connection. The scalar and angular jets
held fixed in the principal variation are explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators

def externalEmbedding(h:BMat)(c:ℝ):TotalMat:=Matrix.fromBlocks (c•h) 0 0 0

theorem actual_block_metric(g K:BMat)(Δ L:ℝ)(C:Matrix T X ℝ):
    warpedBlock g K Δ L C=
      Matrix.fromBlocks ((sqrt Δ•g)+Cᵀ*((L^2/sqrt Δ)•K)*C)
        (Cᵀ*((L^2/sqrt Δ)•K)) (((L^2/sqrt Δ)•K)*C) (((L^2/sqrt Δ)•K)):=by
  unfold warpedBlock triangular
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp

theorem actual_external_metric_linear(g h K:BMat)(Δ L t:ℝ)(C:Matrix T X ℝ):
    warpedBlock (g+t•h) K Δ L C=
      warpedBlock g K Δ L C+t•externalEmbedding h (sqrt Δ):=by
  rw [actual_block_metric,actual_block_metric]
  unfold externalEmbedding
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem externalEmbedding_entry(h:BMat)(c:ℝ)(i j:Total):
    externalEmbedding h c i j=
      match i,j with
      | .inl μ,.inl ν=>c*h μ ν
      | _,_=>0:=by
  cases i <;> cases j <;> simp [externalEmbedding,Matrix.smul_apply,smul_eq_mul]

theorem actual_external_metric_jet(g h K:BMat)(Δ L:ℝ)(C:Matrix T X ℝ)
    (i j:Total):
    HasDerivAt (fun t:ℝ=>warpedBlock (g+t•h) K Δ L C i j)
      (externalEmbedding h (sqrt Δ) i j) 0:=by
  simp_rw [actual_external_metric_linear,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (externalEmbedding h (sqrt Δ) i j)).const_add
    (warpedBlock g K Δ L C i j)

/-- Literal ordinary second coordinate variation of the original
external metric in any chosen direction, holding the lower
external value and first derivative unchanged. This is the
quadratic directional test of the principal scalar coefficient. -/
theorem actual_external_metric_second(g h K:BMat)(Δ L:ℝ)(C:Matrix T X ℝ)
    (i j:Total):
    HasDerivAt (deriv (fun t:ℝ=>warpedBlock (g+(t^2/2)•h) K Δ L C i j))
      (externalEmbedding h (sqrt Δ) i j) 0:=by
  have J (t:ℝ):HasDerivAt (fun s:ℝ=>warpedBlock (g+(s^2/2)•h) K Δ L C i j)
      (t*externalEmbedding h (sqrt Δ) i j) t:=by
    simp_rw [actual_external_metric_linear,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    apply ((((hasDerivAt_pow 2 t).div_const 2).mul_const
      (externalEmbedding h (sqrt Δ) i j)).const_add (warpedBlock g K Δ L C i j)).congr_deriv
    ring
  have E:(deriv (fun t:ℝ=>warpedBlock (g+(t^2/2)•h) K Δ L C i j))=
      fun t=>t*externalEmbedding h (sqrt Δ) i j:=funext fun t=>(J t).deriv
  rw [E]
  simpa using (hasDerivAt_id' (0:ℝ)).mul_const (externalEmbedding h (sqrt Δ) i j)
#print axioms actual_external_metric_linear
#print axioms actual_external_metric_second
end AdS5CFT4.Gauge.KKNonAbelian
