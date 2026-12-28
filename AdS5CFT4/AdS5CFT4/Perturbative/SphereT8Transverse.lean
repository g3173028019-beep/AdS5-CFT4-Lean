import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic

/-! Actual ten-dimensional Lorentz-index matrix contraction for four
massless NS sector vector polarizations along one fixed unit spacelike
spectator e, orthogonal to each momentum. Take mostly-minus η. The
standard t₈ trace formula is physical tensor input (Peeters et al.,
hep-th/0010167, B.12); all matrix products/traces below are computed
from literal F_i=k_i⊗e_flat−e⊗k_i_flat. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ReggeT8
open Matrix Finset
open scoped BigOperators Matrix
abbrev V:=Fin 10→ℝ
abbrev Mat:=Matrix (Fin 10) (Fin 10) ℝ

def metric (i:Fin 10):ℝ:=if i=0 then 1 else -1
def dot (a b:V):ℝ:=∑ i:Fin 10,metric i*a i*b i
def rankOne (a b:V):Mat:=fun i j=>a i*(metric j*b j)
def F (k e:V):Mat:=rankOne k e-rankOne e k

theorem dot_comm (a b:V):dot a b=dot b a:=by
  unfold dot
  apply sum_congr rfl
  intro i _
  ring

theorem rank_mul (a b c d:V):
    rankOne a b*rankOne c d=dot b c • rankOne a d:=by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply]
  unfold rankOne dot
  simp only [smul_eq_mul]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  ring

theorem rank_trace (a b:V):trace (rankOne a b)=dot a b:=by
  unfold trace dot
  apply sum_congr rfl
  intro i _
  change a i*(metric i*b i)=metric i*a i*b i
  ring

theorem lowered_antisymmetric(k e:V)(i j:Fin 10):metric i*F k e i j= -metric j*F k e j i:=by
  unfold F
  simp only [Matrix.sub_apply]
  unfold rankOne
  ring

theorem F_pair (k l e:V)(hk:dot k e=0)(hl:dot l e=0)(he:dot e e= -1):
    F k e*F l e=rankOne k l-dot k l • rankOne e e:=by
  unfold F
  rw [sub_mul,mul_sub,mul_sub,rank_mul,rank_mul,rank_mul,rank_mul,
    dot_comm e l,hl,he,hk]
  simp

theorem F_pair_trace (k l e:V)(hk:dot k e=0)(hl:dot l e=0)(he:dot e e= -1):
    trace (F k e*F l e)=2*dot k l:=by
  rw [F_pair k l e hk hl he,trace_sub,trace_smul,rank_trace,rank_trace,he]
  simp [smul_eq_mul]
  ring

theorem F_four_trace (a b c d e:V)(ha:dot a e=0)(hb:dot b e=0)(hc:dot c e=0)(hd:dot d e=0)(he:dot e e= -1):
    trace (F a e*F b e*F c e*F d e)=dot b c*dot a d+dot a b*dot c d:=by
  rw [mul_assoc (F a e*F b e) (F c e) (F d e),
    F_pair a b e ha hb he,F_pair c d e hc hd he,sub_mul,mul_sub,mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    rank_mul,rank_mul,rank_mul,rank_mul]
  simp only [hb,ha,hc,hd,he,dot_comm e c,zero_smul,mul_zero,smul_zero,sub_zero]
  simp only [trace_sub,trace_smul,rank_trace,he,smul_eq_mul,trace_zero]
  ring

def t8 (A B C D:Mat):ℝ:=
  8*(trace (A*B*C*D)+trace (A*C*B*D)+trace (A*C*D*B))-
    2*(trace (A*B)*trace (C*D)+trace (A*C)*trace (B*D)+trace (A*D)*trace (B*C))

theorem t8_transverse (a b c d e:V)(ha:dot a e=0)(hb:dot b e=0)(hc:dot c e=0)(hd:dot d e=0)(he:dot e e= -1):
    t8 (F a e) (F b e) (F c e) (F d e)=
      8*(dot a b*dot c d+dot a c*dot b d+dot a d*dot b c):=by
  unfold t8
  rw [F_four_trace a b c d e ha hb hc hd he,F_four_trace a c b d e ha hc hb hd he,
    F_four_trace a c d b e ha hc hd hb he,
    F_pair_trace a b e ha hb he,F_pair_trace c d e hc hd he,
    F_pair_trace a c e ha hc he,F_pair_trace b d e hb hd he,
    F_pair_trace a d e ha hd he,F_pair_trace b c e hb hc he,
    dot_comm c b,dot_comm d b]
  ring

#print axioms rank_mul
#print axioms F_pair_trace
#print axioms F_four_trace
#print axioms t8_transverse
end AdS5CFT4.Perturbative.ReggeT8
