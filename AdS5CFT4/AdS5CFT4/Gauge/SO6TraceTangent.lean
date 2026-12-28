import AdS5CFT4.Gauge.SO6Noether
/-! Trace-orthogonal complement of the unimodular linear tangent
in the symmetric six-matrix space, using the actual positive
trace-square pairing of a real symmetric matrix. Determinant-one
tangent interpretation uses the independent Jacobi derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators
theorem trace_square_symmetric {B:Mat}(h:Bᵀ=B):
    (B*B).trace=∑i:Fin 6,∑j:Fin 6,(B i j)^2:=by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  have E:B j i=B i j:=congrFun (congrFun h i) j
  rw [E,pow_two]

theorem symmetric_trace_definite {B:Mat}(h:Bᵀ=B)(z:(B*B).trace=0):B=0:=by
  rw [trace_square_symmetric h] at z
  ext i j
  have h0:∑j:Fin 6,(B i j)^2=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))).mp z i (Finset.mem_univ i)
  have h1: (B i j)^2=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)).mp h0 j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp h1

theorem sym_tangent_complement {T E:Mat}(hn:T.det≠0)(ht:Tᵀ=T)(he:Eᵀ=E):
    (∀H:Mat,Hᵀ=H→(T⁻¹*H).trace=0→(H*E).trace=0) ↔
      E=((T*E).trace/6)•T⁻¹:=by
  let ell:ℝ:=(T*E).trace/6
  have L:=Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hn)
  constructor
  · intro station
    have P(B:Mat)(hb:Bᵀ=B):(B*(E-ell•T⁻¹)).trace=0:=by
      let H:=B-((T⁻¹*B).trace/6)•T
      have HS:Hᵀ=H:=by simp [H,Matrix.transpose_sub,Matrix.transpose_smul,hb,ht]
      have tr:(T⁻¹*H).trace=0:=by
        unfold H
        rw [Matrix.mul_sub,Matrix.mul_smul,L,Matrix.trace_sub,Matrix.trace_smul]
        norm_num [Matrix.trace_one,smul_eq_mul]
      have S:=station H HS tr
      unfold H at S
      rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul] at S
      rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
        Matrix.trace_mul_comm B T⁻¹]
      dsimp [ell]
      simp only [smul_eq_mul] at S ⊢
      linear_combination S
    let B:=E-ell•T⁻¹
    have bs:Bᵀ=B:=by simp [B,Matrix.transpose_sub,Matrix.transpose_smul,he,inverse_symmetric ht]
    have z:(B*B).trace=0:=P B bs
    exact sub_eq_zero.mp (symmetric_trace_definite bs z)
  · intro eq H hH htr
    rw [eq,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_mul_comm H T⁻¹,htr,smul_zero]

theorem actual_constraint_comm {T E:Mat}(hn:T.det≠0)(ht:Tᵀ=T)(he:Eᵀ=E)
    (station:∀H:Mat,Hᵀ=H→(T⁻¹*H).trace=0→(H*E).trace=0):
    bracket T E=0:=by
  have D: E=((T*E).trace/6)•T⁻¹:=(sym_tangent_complement hn ht he).mp station
  conv_lhs=>rw [D]
  unfold bracket
  rw [Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),sub_self]

#print axioms symmetric_trace_definite
#print axioms sym_tangent_complement
#print axioms actual_constraint_comm
end AdS5CFT4.Gauge.SO6
