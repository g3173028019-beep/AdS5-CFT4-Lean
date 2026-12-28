import AdS5CFT4.Gauge.STUHelicalExteriorEL
import AdS5CFT4.Gauge.KIScalarAllWork
/-! Strict high-momentum certificate for the actual four-field
potential from the transverse STU Einstein–Maxwell–CS reduction.
CS may be indefinite; the positive charge-square term is retained
and diagonal dominance is imposed on the *actual* coefficients.
Signs of E_i and helicity k are arbitrary. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Finset
open AdS5CFT4.Gauge.KIAll (absSq absSq_nonneg absSq_eq_zero)
open scoped BigOperators ComplexConjugate
abbrev CVec:=Fin 3→ℂ
def overlapC(D:Data)(a:CVec):ℂ:=∑i:Fin 3,(D.Q i:ℂ)*a i
def chargeDifference(D:Data)(k:ℝ)(a:CVec)(y:ℂ):ℂ:=overlapC D a-(k:ℂ)*y
def crossterm(x y:ℂ):ℝ:=(conj x*y).re
def csC(D:Data)(k:ℝ)(a:CVec):ℝ:=
  2*D.c*k*(D.E 2*crossterm (a 0) (a 1)+D.E 1*crossterm (a 0) (a 2)+
    D.E 0*crossterm (a 1) (a 2))
def potC(D:Data)(k:ℝ)(a:CVec)(y:ℂ):ℝ:=
  (∑i:Fin 3,gmass D k i*absSq (a i))+rank D*absSq (chargeDifference D k a y)+csC D k a
def normal(D:Data)(a:CVec)(i:Fin 3):ℂ:=(Real.sqrt (D.Z i):ℂ)*a i
def kap(D:Data)(i j l:Fin 3):ℝ:=D.R*(abs (D.E l))/(Real.sqrt (D.Z i)*Real.sqrt (D.Z j))
def scale(D:Data)(k:ℝ):ℝ:=D.c*(abs k)/D.R
def strictHigh(D:Data)(k:ℝ):Prop:=
  kap D 0 1 2+kap D 0 2 1<(abs k) ∧
  kap D 0 1 2+kap D 1 2 0<(abs k) ∧
  kap D 0 2 1+kap D 1 2 0<(abs k)
theorem pair_abs_bound(r:ℝ)(x y:ℂ):
    -(abs r)*(absSq x+absSq y)≤2*r*crossterm x y:=by
  have N1:=absSq_nonneg (x+y)
  have N2:=absSq_nonneg (x-y)
  unfold absSq crossterm at *
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im] at *
  by_cases S:0≤r
  · rw [abs_of_nonneg S]
    nlinarith only [mul_nonneg S N1]
  · have T:0≤-r:=by linarith
    rw [abs_of_neg (lt_of_not_ge S)]
    nlinarith only [mul_nonneg T N2]
theorem norm_weight(D:Data)(a:CVec)(i:Fin 3):
    absSq (normal D a i)=D.Z i*absSq (a i):=by
  have E:=Real.sq_sqrt (D.Zpos i).le
  unfold normal absSq
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero]
  nlinarith only [congrArg (fun t:ℝ=>t*((a i).re^2+(a i).im^2)) E]
theorem norm_cross(D:Data)(a:CVec)(i j:Fin 3):
    crossterm (normal D a i) (normal D a j)=
      Real.sqrt (D.Z i)*Real.sqrt (D.Z j)*crossterm (a i) (a j):=by
  unfold crossterm normal
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring
theorem abs_cs_coeff(D:Data)(k:ℝ)(i j l:Fin 3):
    abs (D.c*k*D.E l/(Real.sqrt (D.Z i)*Real.sqrt (D.Z j)))=scale D k*kap D i j l:=by
  rw [abs_div,abs_mul,abs_mul,abs_of_pos D.cpos,
    abs_of_pos (mul_pos (Real.sqrt_pos.mpr (D.Zpos i)) (Real.sqrt_pos.mpr (D.Zpos j)))]
  unfold scale kap
  field_simp [D.Rpos.ne',(Real.sqrt_pos.mpr (D.Zpos i)).ne',(Real.sqrt_pos.mpr (D.Zpos j)).ne'] <;>ring
theorem pair_bound(D:Data)(k:ℝ)(a:CVec)(i j l:Fin 3):
    -scale D k*kap D i j l*(absSq (normal D a i)+absSq (normal D a j))
       ≤2*D.c*k*D.E l*crossterm (a i) (a j):=by
  have H:=pair_abs_bound (D.c*k*D.E l/(Real.sqrt (D.Z i)*Real.sqrt (D.Z j)))
    (normal D a i) (normal D a j)
  rw [abs_cs_coeff,norm_cross] at H
  have E:2*(D.c*k*D.E l/(Real.sqrt (D.Z i)*Real.sqrt (D.Z j)))*
      (Real.sqrt (D.Z i)*Real.sqrt (D.Z j)*crossterm (a i) (a j))=
      2*D.c*k*D.E l*crossterm (a i) (a j):=by
    field_simp [(Real.sqrt_pos.mpr (D.Zpos i)).ne',(Real.sqrt_pos.mpr (D.Zpos j)).ne'] <;>ring
  rw [E] at H
  linarith only [H]
theorem gmass_norm(D:Data)(k:ℝ)(a:CVec)(i:Fin 3):
    gmass D k i*absSq (a i)=scale D k*(abs k)*absSq (normal D a i):=by
  rw [norm_weight]
  unfold gmass scale
  have H:(abs k)*(abs k)=k^2:=by rw [←pow_two,sq_abs]
  linear_combination (D.c*D.Z i*absSq (a i)/D.R)*(-H)
theorem actual_potential_lower(D:Data)(k:ℝ)(a:CVec)(y:ℂ):
    scale D k*((abs k)-kap D 0 1 2-kap D 0 2 1)*absSq (normal D a 0)+
      scale D k*((abs k)-kap D 0 1 2-kap D 1 2 0)*absSq (normal D a 1)+
      scale D k*((abs k)-kap D 0 2 1-kap D 1 2 0)*absSq (normal D a 2)+
      rank D*absSq (chargeDifference D k a y)≤potC D k a y:=by
  have P:=pair_bound D k a 0 1 2
  have Q:=pair_bound D k a 0 2 1
  have R:=pair_bound D k a 1 2 0
  unfold potC csC
  simp only [Fin.sum_univ_three,gmass_norm]
  linarith only [P,Q,R]
theorem positive_high(D:Data){k:ℝ}(hk:k≠0)(H:strictHigh D k)(a:CVec)(y:ℂ):
    0≤potC D k a y ∧ (potC D k a y=0→(∀i,a i=0)∧y=0):=by
  have S:0<scale D k:=div_pos (mul_pos D.cpos (abs_pos.mpr hk)) D.Rpos
  have H0:0<(abs k)-kap D 0 1 2-kap D 0 2 1:=by linarith [H.1]
  have H1:0<(abs k)-kap D 0 1 2-kap D 1 2 0:=by linarith [H.2.1]
  have H2:0<(abs k)-kap D 0 2 1-kap D 1 2 0:=by linarith [H.2.2]
  have R:0<rank D:=div_pos D.cpos (pow_pos D.Rpos _)
  have E0:=mul_nonneg (mul_pos S H0).le (absSq_nonneg (normal D a 0))
  have E1:=mul_nonneg (mul_pos S H1).le (absSq_nonneg (normal D a 1))
  have E2:=mul_nonneg (mul_pos S H2).le (absSq_nonneg (normal D a 2))
  have E3:=mul_nonneg R.le (absSq_nonneg (chargeDifference D k a y))
  have H:=actual_potential_lower D k a y
  refine ⟨by linarith only [E0,E1,E2,E3,H],?_⟩
  intro E
  have D0:absSq (normal D a 0)=0:=(mul_eq_zero.mp (show (scale D k*(abs k-kap D 0 1 2-kap D 0 2 1))*absSq (normal D a 0)=0 by linarith only [E0,E1,E2,E3,H,E])).resolve_left (mul_pos S H0).ne'
  have D1:absSq (normal D a 1)=0:=(mul_eq_zero.mp (show (scale D k*(abs k-kap D 0 1 2-kap D 1 2 0))*absSq (normal D a 1)=0 by linarith only [E0,E1,E2,E3,H,E])).resolve_left (mul_pos S H1).ne'
  have D2:absSq (normal D a 2)=0:=(mul_eq_zero.mp (show (scale D k*(abs k-kap D 0 2 1-kap D 1 2 0))*absSq (normal D a 2)=0 by linarith only [E0,E1,E2,E3,H,E])).resolve_left (mul_pos S H2).ne'
  have D3:absSq (chargeDifference D k a y)=0:=(mul_eq_zero.mp (show rank D*absSq (chargeDifference D k a y)=0 by linarith only [E0,E1,E2,E3,H,E])).resolve_left R.ne'
  have N:∀i,normal D a i=0:=by
    intro i
    fin_cases i
    · exact absSq_eq_zero D0
    · exact absSq_eq_zero D1
    · exact absSq_eq_zero D2
  have A:∀i,a i=0:=fun i=>(mul_eq_zero.mp (N i)).resolve_left (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (D.Zpos i)).ne')
  have B:=absSq_eq_zero D3
  unfold chargeDifference overlapC at B
  simp only [A,mul_zero,Finset.sum_const_zero,zero_sub,neg_eq_zero] at B
  exact ⟨A,(mul_eq_zero.mp B).resolve_left (ofReal_ne_zero.mpr hk)⟩
#print axioms pair_abs_bound
#print axioms positive_high
end AdS5CFT4.Gauge.STUHelicalExterior
