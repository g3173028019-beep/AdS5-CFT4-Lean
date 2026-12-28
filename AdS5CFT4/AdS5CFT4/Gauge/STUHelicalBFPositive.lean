import AdS5CFT4.Gauge.STUHelicalBFDet
import Mathlib.Topology.Order.IntermediateValue
/-! Sylvester's leading-minor continuity argument keeps the physical
electric couplings fixed. It is a path in the entire real signed
momentum line, not an interpolation through unphysical charges. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalBF
open Matrix Real Set
open scoped BigOperators
def minor2(e:Vec)(k:ℝ):ℝ:=
  D e k 0 0*D e k 1 1-(D e k 0 1)^2
def minor13(e:Vec)(k:ℝ):ℝ:=
  D e k 0 0*D e k 2 2-(D e k 0 2)^2
def crossMinor(e:Vec)(k:ℝ):ℝ:=
  D e k 0 0*D e k 1 2-D e k 0 1*D e k 0 2

theorem first_minor_positive(e:Vec)(k:ℝ):0<D e k 0 0:=by
  change 0<b k^2+k*b k*0+e 0*e 0/4
  nlinarith [sq_pos_of_pos (b_positive k),sq_nonneg (e 0)]

theorem minor_identity(e:Vec)(k:ℝ):
    D e k 0 0*(D e k).det=minor2 e k*minor13 e k-(crossMinor e k)^2:=by
  rw [Matrix.det_fin_three]
  unfold minor2 minor13 crossMinor
  rw [symmetric e k 1 0,symmetric e k 2 0,symmetric e k 2 1]
  ring

theorem minor2_ne(e:Vec)(k:ℝ)(en:normSq e=2)(ep:∀i,0<gap e i):
    minor2 e k≠0:=by
  intro H
  have A:=minor_identity e k
  rw [H,zero_mul,zero_sub] at A
  exact (not_lt_of_ge (show -(crossMinor e k)^2≤0 by nlinarith [sq_nonneg (crossMinor e k)]))
    (A ▸ mul_pos (first_minor_positive e k) (determinant_positive e k en ep))

theorem minor2_start(e:Vec):minor2 e 0=1/256+(e 0^2+e 1^2)/64:=by
  norm_num [minor2,D,S,b]
  ring

theorem minor2_continuous(e:Vec):Continuous (minor2 e):=by
  have H:Continuous (fun k:ℝ=>
      ((k^2+1/4)^2+e 0*e 0/4)*((k^2+1/4)^2+e 1*e 1/4)-
        (k*(k^2+1/4)*e 2+e 0*e 1/4)^2):=by fun_prop
  convert H using 1
  funext k
  norm_num [minor2,D,S,b]

theorem minor2_positive(e:Vec)(k:ℝ)(en:normSq e=2)(ep:∀i,0<gap e i):
    0<minor2 e k:=by
  have H0:0<minor2 e 0:=by rw [minor2_start];positivity
  by_contra E
  have Hk:minor2 e k≤0:=le_of_not_gt E
  have C:Continuous (minor2 e):=minor2_continuous e
  rcases le_total (0:ℝ) k with hk|hk
  · obtain ⟨x,_,hx⟩:=intermediate_value_Icc' hk C.continuousOn
      (show (0:ℝ)∈Icc (minor2 e k) (minor2 e 0) from ⟨Hk,H0.le⟩)
    exact minor2_ne e x en ep hx
  · obtain ⟨x,_,hx⟩:=intermediate_value_Icc hk C.continuousOn
      (show (0:ℝ)∈Icc (minor2 e k) (minor2 e 0) from ⟨Hk,H0.le⟩)
    exact minor2_ne e x en ep hx

def quadratic(A:Matrix (Fin 3) (Fin 3) ℝ)(x:Vec):ℝ:=
  ∑i:Fin 3, x i*(∑j:Fin 3,A i j*x j)
theorem actual_ldl(e:Vec)(k:ℝ)(x:Vec)(en:normSq e=2)(ep:∀i,0<gap e i):
    quadratic (D e k) x=
      D e k 0 0*(x 0+D e k 0 1/D e k 0 0*x 1+D e k 0 2/D e k 0 0*x 2)^2+
      minor2 e k/D e k 0 0*(x 1+crossMinor e k/minor2 e k*x 2)^2+
      (D e k).det/minor2 e k*x 2^2:=by
  have H1: D e k 0 0≠0:=(first_minor_positive e k).ne'
  have H2: minor2 e k≠0:=minor2_ne e k en ep
  unfold quadratic
  simp only [Fin.sum_univ_three]
  rw [Matrix.det_fin_three,symmetric e k 1 0,symmetric e k 2 0,symmetric e k 2 1]
  unfold minor2 at H2
  unfold minor2 crossMinor
  field_simp [H1,H2] <;>ring

theorem threshold_positive(e:Vec)(k:ℝ)(x:Vec)(en:normSq e=2)
    (ep:∀i,0<gap e i)(xn:x≠fun _=>0):0<quadratic (D e k) x:=by
  rw [actual_ldl e k x en ep]
  have A:=first_minor_positive e k
  have B:=minor2_positive e k en ep
  have C:=determinant_positive e k en ep
  have P:=div_pos B A
  have Q:=div_pos C B
  by_cases h2:x 2=0
  · by_cases h1:x 1=0
    · have h0:x 0≠0:=by
        intro eq
        apply xn
        funext i
        change x i=0
        fin_cases i <;> first | exact eq | exact h1 | exact h2
      simp only [h1,h2,mul_zero,add_zero,zero_pow (by norm_num:2≠0)]
      exact mul_pos A (sq_pos_of_ne_zero h0)
    · simp only [h2,mul_zero,add_zero,zero_pow (by norm_num:2≠0)]
      exact add_pos_of_nonneg_of_pos (mul_nonneg A.le (sq_nonneg _)) (mul_pos P (sq_pos_of_ne_zero h1))
  · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg A.le (sq_nonneg _))
        (mul_nonneg P.le (sq_nonneg _))) (mul_pos Q (sq_pos_of_ne_zero h2))

#print axioms minor2_positive
#print axioms actual_ldl
#print axioms threshold_positive
end AdS5CFT4.Gauge.STUHelicalBF
