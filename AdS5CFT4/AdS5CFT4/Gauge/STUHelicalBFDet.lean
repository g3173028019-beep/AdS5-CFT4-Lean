import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Planar three-charge helicity pencil at the AdS2 BF threshold.
The finite-dimensional determinant certificate is polynomial in the
physical signed electric couplings and the signed spatial momentum.
No equal-charge or equal-two-charge restriction. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalBF
open Matrix Real
open scoped BigOperators
def Vec:=Fin 3→ℝ
def b(k:ℝ):ℝ:=k^2+1/4
def S(e:Vec):Matrix (Fin 3) (Fin 3) ℝ:=
  !![0,e 2,e 1; e 2,0,e 0; e 1,e 0,0]
def D(e:Vec)(k:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>(if i=j then b k^2 else 0)+k*b k*S e i j+e i*e j/4
def gap(e:Vec)(i:Fin 3):ℝ:=1-(e i)^2
def normSq(e:Vec):ℝ:=e 0^2+e 1^2+e 2^2
def symbol(e:Vec)(k:ℝ):ℝ:=
  (k*e 0*e 1*e 2+(4*k^2-3)*(4*k^2+1)/16)^2+
    k^2*gap e 0*gap e 1*gap e 2
theorem b_positive(k:ℝ):0<b k:=by unfold b;positivity
theorem symmetric(e:Vec)(k:ℝ)(i j:Fin 3):D e k i j=D e k j i:=by
  fin_cases i <;>fin_cases j <;>norm_num [D,S] <;>ring

theorem threshold_determinant(e:Vec)(k:ℝ)(en:normSq e=2):
    (D e k).det=(b k)^2*symbol e k:=by
  have hn:e 0^2+e 1^2+e 2^2-2=0:=sub_eq_zero.mpr en
  rw [Matrix.det_fin_three]
  norm_num [D,S,b,symbol,gap]
  linear_combination
    -(4*k^2+1)^2*(64*k^6+16*k^4+16*k^2*(e 0)^2+
      16*k^2*(e 1)^2+16*k^2*(e 2)^2-36*k^2-1)/1024*hn

theorem symbol_positive(e:Vec)(k:ℝ)(ep:∀i,0<gap e i):0<symbol e k:=by
  by_cases hz:k=0
  · subst k;norm_num [symbol]
  · unfold symbol
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hz) (ep 0)) (ep 1)) (ep 2))

theorem determinant_positive(e:Vec)(k:ℝ)(en:normSq e=2)
    (ep:∀i,0<gap e i):0<(D e k).det:=by
  rw [threshold_determinant e k en]
  exact mul_pos (sq_pos_of_pos (b_positive k)) (symbol_positive e k ep)

#print axioms threshold_determinant
#print axioms determinant_positive
end AdS5CFT4.Gauge.STUHelicalBF
