import AdS5CFT4.Gauge.SO6Noether
import AdS5CFT4.Gauge.IIBKKTensorRR
/-! Genuine unimodularity tangent condition and its exact
trace-orthogonal complement on the real symmetric scalar slice.
The constrained local scalar Euler row is proportional to T⁻¹,
not identically zero as a 36-component unconstrained row. This
implies the commutator [T,E_T]=0 required by the vector Ward identity.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators

theorem true_determinant_tangent {T:Mat}(ht:T.det=1)(H:Mat):
    HasDerivAt (fun t:ℝ=>(T+t•H).det) 0 0 ↔(T⁻¹*H).trace=0:=by
  have D:=AdS5CFT4.Gauge.IIBLinear.GL.determinant_general_jet T H (by rw [ht];norm_num)
  rw [ht,one_mul] at D
  exact ⟨fun h=>D.unique h,fun h=>D.congr_deriv h⟩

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
        ring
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

theorem scalarRow_symmetric {S P DP:Mat}(hs:Sᵀ=S)(hp:Pᵀ=P)(hd:DPᵀ=DP):
    (scalarRow S P DP)ᵀ=scalarRow S P DP:=by
  unfold scalarRow
  simp only [Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,hs,hp,hd]
  congr 1
  noncomm_ring

theorem gaugeScalarRow_symmetric {S F:Mat}(hs:Sᵀ=S)(hf:Fᵀ= -F):
    (gaugeScalarRow S F)ᵀ=gaugeScalarRow S F:=by
  unfold gaugeScalarRow
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,hs,hf]
  congr 1
  noncomm_ring

theorem potentialRow_symmetric {T:Mat}(ht:Tᵀ=T)(g:ℝ):
    (potentialRow g T)ᵀ=potentialRow g T:=by
  simp [potentialRow,Matrix.transpose_smul,Matrix.transpose_sub,ht]

theorem scalarEuler_symmetric {T:Mat}(ht:Tᵀ=T)(g:ℝ)(P DP:Ix→Mat)(F:Ix→Ix→Mat)
    (hp:∀i,(P i)ᵀ=P i)(hd:∀i,(DP i)ᵀ=DP i)(hf:∀i j,(F i j)ᵀ= -F i j):
    (scalarEuler g T P DP F)ᵀ=scalarEuler g T P DP F:=by
  unfold scalarEuler
  simp only [Matrix.transpose_add,Matrix.transpose_sum,Matrix.transpose_smul,
    scalarRow_symmetric (inverse_symmetric ht) (hp _) (hd _),
    gaugeScalarRow_symmetric (inverse_symmetric ht) (hf _ _),potentialRow_symmetric ht]

theorem actual_constraint_comm {T E:Mat}(hn:T.det≠0)(ht:Tᵀ=T)(he:Eᵀ=E)
    (station:∀H:Mat,Hᵀ=H→(T⁻¹*H).trace=0→(H*E).trace=0):
    bracket T E=0:=by
  have D: E=((T*E).trace/6)•T⁻¹:=(sym_tangent_complement hn ht he).mp station
  rw [D]
  unfold bracket
  rw [Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),sub_self]

#print axioms true_determinant_tangent
#print axioms symmetric_trace_definite
#print axioms sym_tangent_complement
#print axioms scalarEuler_symmetric
#print axioms actual_constraint_comm
end AdS5CFT4.Gauge.SO6
