import AdS5CFT4.Moduli.D3MovingScalarDetExpansion

/-! Coefficients extracted from the actual 4×6 derivative Gram,
including all parallel–orthogonal terms. Spatial derivatives are
summed over all three original brane spatial directions. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Finset Real
open scoped BigOperators
open ProbeGrad (Mat Grad gradGram)

def timeSq(Q:Grad):ℝ:=∑I:Fin 6,(Q 0 I)^2
def spaceSq(Q:Grad):ℝ:=∑I:Fin 6,((Q 1 I)^2+(Q 2 I)^2+(Q 3 I)^2)
def spaceAlong(Q:Grad):ℝ:=(Q 1 0)^2+(Q 2 0)^2+(Q 3 0)^2
def timeOrth(Q:Grad):ℝ:=∑I∈(univ.erase (0:Fin 6)),(Q 0 I)^2
def spaceOrth(Q:Grad):ℝ:=∑I∈(univ.erase (0:Fin 6)),((Q 1 I)^2+(Q 2 I)^2+(Q 3 I)^2)

theorem time_split(Q:Grad):timeSq Q=(Q 0 0)^2+timeOrth Q:=by
  unfold timeSq timeOrth
  have E:=sum_erase_add (univ:Finset (Fin 6)) (fun I=>(Q 0 I)^2) (mem_univ (0:Fin 6))
  linarith

theorem space_split(Q:Grad):spaceSq Q=spaceAlong Q+spaceOrth Q:=by
  unfold spaceSq spaceAlong spaceOrth
  have E:=sum_erase_add (univ:Finset (Fin 6)) (fun I=>(Q 1 I)^2+(Q 2 I)^2+(Q 3 I)^2) (mem_univ (0:Fin 6))
  linarith

theorem gram_diagonal (Q:Grad)(i:Fin 4):
    gradGram Q i i=∑I:Fin 6,(Q i I)^2:=by
  simp [gradGram,Matrix.mul_apply,Matrix.transpose_apply,pow_two]

theorem cross_entry(H v:ℝ)(Q:Grad)(i j:Fin 4):
    normCross H v Q i j=(if i=0 then -(slowFactor H v)⁻¹ else 1)*cross H v Q i j:=by
  simp [normCross,baseInv,Matrix.diagonal_mul]

theorem cross_trace (H v:ℝ)(Q:Grad):
    (normCross H v Q).trace= -2*H*v*Q 0 0/slowFactor H v:=by
  simp [Matrix.trace,Fin.sum_univ_four,cross_entry,cross,timeAxis]
  ring

theorem cross_trace_square(H v:ℝ)(Q:Grad):
    (normCross H v Q*normCross H v Q).trace=
      4*H^2*v^2*(Q 0 0)^2/(slowFactor H v)^2-
      2*H^2*v^2*spaceAlong Q/slowFactor H v:=by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,cross_entry,cross,timeAxis,spaceAlong]
  ring

theorem quad_trace(H v:ℝ)(Q:Grad):
    (normQuad H v Q).trace=H*(-timeSq Q/slowFactor H v+spaceSq Q):=by
  unfold normQuad baseInv quad
  simp only [Matrix.trace,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  rw [Fin.sum_univ_four]
  norm_num
  simp_rw [gram_diagonal]
  unfold timeSq spaceSq
  simp only [sum_add_distrib]
  ring

theorem physical_linear_coeff {H v:ℝ}(sp:0<slowFactor H v)(Q:Grad):
    slowFactor H v*(normCross H v Q).trace= -2*H*v*Q 0 0:=by
  rw [cross_trace]
  field_simp [sp.ne']

theorem physical_quad_coeff {H v:ℝ}(sp:0<slowFactor H v)(Q:Grad):
    normRemainder H v 0 Q=
      -H*timeSq Q+H*spaceAlong Q+H*slowFactor H v*spaceOrth Q:=by
  rw [remainder_zero,quad_trace,cross_trace,cross_trace_square,space_split]
  field_simp [sp.ne']
  unfold slowFactor
  ring

#print axioms cross_trace_square
#print axioms physical_quad_coeff
end AdS5CFT4.Moduli.MovingScalar
