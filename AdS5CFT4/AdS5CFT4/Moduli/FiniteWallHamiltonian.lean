import AdS5CFT4.Moduli.FiniteWallStress
import Mathlib.LinearAlgebra.Matrix.Trace
/-! The finite-wall scalar Hamiltonian constraint in literal mixed
tensor matrix invariants. Arbitrary extrinsic tensor (not assumed
diagonalizable in Lorentz signature); intrinsic curvature zero and
the scalar Gauss constraint are the geometric input of the general
identity. The black D3 instance below verifies the constraint itself. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteWall
open Matrix Black
open scoped BigOperators

abbrev Mat:=Matrix (Fin 4) (Fin 4) ℝ
def subtracted (L:ℝ)(K:Mat):Mat:=(K.trace-3/L) • (1:Mat)-K
def quadratic (B:Mat):ℝ:=(B*B).trace-B.trace^2/3

theorem actual_subtracted_trace (L:ℝ)(K:Mat):
    (subtracted L K).trace=3*K.trace-12/L:=by
  simp [subtracted,trace_sub,trace_smul,trace_one,smul_eq_mul]
  ring

theorem actual_subtracted_square (L:ℝ)(K:Mat):
    ((subtracted L K)*(subtracted L K)).trace=
      4*(K.trace-3/L)^2-2*(K.trace-3/L)*K.trace+(K*K).trace:=by
  unfold subtracted
  rw [sub_mul,mul_sub,mul_sub]
  simp [trace_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,trace_one,smul_eq_mul]
  ring

theorem scalar_constraint_identity {L:ℝ}(Lp:0<L)(K:Mat):
    quadratic (subtracted L K)=2*(subtracted L K).trace/L+
      (12/L^2-K.trace^2+(K*K).trace):=by
  unfold quadratic
  rw [actual_subtracted_square,actual_subtracted_trace]
  field_simp [Lp.ne'] <;>ring

def physicalStress (L G:ℝ)(K:Mat):Mat:=(8*Real.pi*G)⁻¹ • subtracted L K

theorem flat_wall_trace_flow {L G:ℝ}(Lp:0<L)(Gp:0<G)(K:Mat)
    (gauss:K.trace^2-(K*K).trace=12/L^2):
    (physicalStress L G K).trace=4*Real.pi*G*L*quadratic (physicalStress L G K):=by
  have H:=scalar_constraint_identity Lp K
  have C:12/L^2-K.trace^2+(K*K).trace=0:=by linarith
  rw [C,add_zero] at H
  unfold physicalStress quadratic
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul]
  unfold quadratic at H
  field_simp [Lp.ne',Gp.ne',Real.pi_ne_zero] at H ⊢
  nlinarith

-- The actual planar-wall second fundamental form satisfies Gauss.
theorem actual_black_wall_gauss {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    (Btrace L H r)^2-((shape L H r .t)^2+∑i:Fin 3,(shape L H r (.y i))^2)=12/L^2:=by
  obtain ⟨ht,hx⟩:=proper_shape Lp Hp hr
  have wp:=wcut_pos Hp hr
  rw [proper_trace Lp Hp hr]
  simp_rw [ht,hx]
  simp
  field_simp [Lp.ne',wp.ne'] <;>ring

def blackExtrinsic (L H r:ℝ):Mat:=diagonal (fun j=>if j=0 then shape L H r .t else shape L H r (.y 0))

theorem actual_black_matrix_gauss {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    (blackExtrinsic L H r).trace^2-(blackExtrinsic L H r*blackExtrinsic L H r).trace=12/L^2:=by
  obtain ⟨ht,hx⟩:=proper_shape Lp Hp hr
  have wp:=wcut_pos Hp hr
  unfold blackExtrinsic
  rw [diagonal_mul_diagonal]
  simp [trace_diagonal,Fin.sum_univ_four,ht,hx]
  field_simp [Lp.ne',wp.ne'] <;>ring

theorem actual_black_trace_flow {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    (physicalStress L G (blackExtrinsic L H r)).trace=
       4*Real.pi*G*L*quadratic (physicalStress L G (blackExtrinsic L H r)):=
  flat_wall_trace_flow Lp Gp _ (actual_black_matrix_gauss Lp Hp hr)

#print axioms flat_wall_trace_flow
#print axioms actual_black_wall_gauss
#print axioms actual_black_trace_flow
end AdS5CFT4.Moduli.FiniteWall
