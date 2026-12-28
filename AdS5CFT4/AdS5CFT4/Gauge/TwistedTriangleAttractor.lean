import AdS5CFT4.Gauge.TwistedTriangleWeights
import AdS5CFT4.Gauge.TwistedMagneticBPS
/-! Positive non-equal magnetic STU constant scalars, actual five
BPS rows of Benini–Bobev (3.20). Algebraic branch variables derived
from these rows, rather than fitting central charge. The physical
five-dimensional consistent truncation and complete Killing-spinor
projector reduction are inputs. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.Triangle
open Real
open AdS5CFT4.Protected.Cartan
open scoped BigOperators
def scale(a:ThreeR):ℝ:=(1/J a)^(1/3:ℝ)
def X(a:ThreeR)(i:Fin 3):ℝ:=scale a*A a i
def E(a:ThreeR):ℝ:=scale a^2*P a
def radius3(L:ℝ)(a:ThreeR):ℝ:=2*L/(scale a*D a)
def radius2Sq(L:ℝ)(a:ThreeR):ℝ:=L^2/E a

theorem scale_pos {a:ThreeR}(ha:Positive a):0<scale a:=Real.rpow_pos_of_pos (by unfold J;exact div_pos zero_lt_one (Jpos ha)) _
theorem scale_cube {a:ThreeR}(ha:Positive a):scale a^3=1/J a:=by
  unfold scale
  rw [←Real.rpow_mul_natCast (div_nonneg zero_le_one (Jpos ha).le) (n:=3)]
  norm_num
theorem Xpos {a:ThreeR}(ha:Positive a)(i:Fin 3):0<X a i:=mul_pos (scale_pos ha) (Apos ha i)
theorem Epos {a:ThreeR}(ha:Positive a):0<E a:=mul_pos (pow_pos (scale_pos ha) _) (Ppos ha)
theorem radius3_pos {a:ThreeR}(ha:Positive a){L:ℝ}(hl:0<L):0<radius3 L a:=div_pos (by positivity) (mul_pos (scale_pos ha) (Dpos ha))
theorem radius2_pos {a:ThreeR}(ha:Positive a){L:ℝ}(hl:0<L):0<radius2Sq L a:=div_pos (by positivity) (Epos ha)

theorem actual_unimodular {a:ThreeR}(ha:Positive a):X a 0*X a 1*X a 2=1:=by
  have sc:=scale_cube ha
  unfold X
  rw [show scale a*A a 0*(scale a*A a 1)*(scale a*A a 2)=scale a^3*J a by unfold J;ring,sc]
  field_simp [(Jpos ha).ne']
theorem sum_X (a:ThreeR):X a 0+X a 1+X a 2=scale a*D a:=by unfold X D;ring

theorem actual_balance {a:ThreeR}(ha:Positive a)(i:Fin 3):
    E a*a i/X a i=scale a*(D a-2*A a i):=by
  unfold E X
  field_simp [(scale_pos ha).ne',(Apos ha i).ne']
  linear_combination (norm:=ring_nf) -actual_individual ha i

theorem true_sum_balance {a:ThreeR}(ha:Positive a):
    E a*(a 0/X a 0+a 1/X a 1+a 2/X a 2)=scale a*D a:=by
  have H0:=actual_balance ha 0
  have H1:=actual_balance ha 1
  have H2:=actual_balance ha 2
  unfold D at *
  linear_combination (norm:=ring_nf) H0+H1+H2

/-- These BPS rows retain the original variable X^I, and X_I=1/(3X^I).
The warps are real functions in the Poincaré chart. -/
def blg(L r:ℝ)(a u:ThreeR)(l W:ℝ):ℝ:=
    deriv (fun _ :ℝ=>warpG L W) r+
    exp (warpF L l r)*(u 0+u 1+u 2)/3-
    exp (warpF L l r)*exp (-2*warpG L W)*(a 0/(3*u 0)+a 1/(3*u 1)+a 2/(3*u 2))
def blf(L r:ℝ)(a u:ThreeR)(l W:ℝ):ℝ:=
    deriv (warpF L l) r+
    exp (warpF L l r)*(u 0+u 1+u 2)/3+
    exp (warpF L l r)*exp (-2*warpG L W)*(a 0/(3*u 0)+a 1/(3*u 1)+a 2/(3*u 2))/2
def bl1(L r:ℝ)(a u:ThreeR)(l W:ℝ):ℝ:=
    deriv (fun _:ℝ=>0) r+
    sqrt 6*exp (warpF L l r)*(u 0+u 1-2*u 2)/3+
    sqrt 6*exp (warpF L l r)*exp (-2*warpG L W)*(a 0/(3*u 0)+a 1/(3*u 1)-2*a 2/(3*u 2))/2
def bl2(L r:ℝ)(a u:ThreeR)(l W:ℝ):ℝ:=
    deriv (fun _:ℝ=>0) r+
    sqrt 2*exp (warpF L l r)*(u 0-u 1)+
    3*sqrt 2*exp (warpF L l r)*exp (-2*warpG L W)*(a 0/(3*u 0)-a 1/(3*u 1))/2

theorem actual_warp_factors {a:ThreeR}(ha:Positive a){L r:ℝ}(hl:0<L)(hr:0<r):
    exp (warpF L (radius3 L a) r)=2/(r*scale a*D a) ∧
    exp (-2*warpG L (radius2Sq L a))=E a:=by
  obtain ⟨F,G⟩:=true_warps hl (radius3_pos ha hl) (radius2_pos ha hl) hr
  rw [F,G]
  unfold radius3 radius2Sq
  constructor <;>field_simp [hl.ne',hr.ne',(scale_pos ha).ne',(Dpos ha).ne',(Epos ha).ne'] <;>ring

theorem actual_bps {a:ThreeR}(ha:Positive a){L r:ℝ}(hl:0<L)(hr:0<r):
    blg L r a (X a) (radius3 L a) (radius2Sq L a)=0 ∧
    blf L r a (X a) (radius3 L a) (radius2Sq L a)=0 ∧
    bl1 L r a (X a) (radius3 L a) (radius2Sq L a)=0 ∧
    bl2 L r a (X a) (radius3 L a) (radius2Sq L a)=0 ∧
    bpsTopological a=0:=by
  obtain ⟨F,G⟩:=actual_warp_factors ha hl hr
  have U:=sum_X a
  have S:=true_sum_balance ha
  have T (i:Fin 3):E a*(a i/(3*X a i))=(scale a*D a-2*X a i)/3:=by
    unfold X
    have T0:=actual_balance ha i
    unfold X at T0
    linear_combination (norm:=ring_nf) T0/3
  -- Move magnetic factor inside the finite sum first, then use the
  -- independently derived balance for each Cartan.
  have Gsum:E a*(a 0/(3*X a 0)+a 1/(3*X a 1)+a 2/(3*X a 2))=scale a*D a/3:=by
    linear_combination (norm:=ring_nf) S/3
  have Gdiff:E a*(a 0/(3*X a 0)+a 1/(3*X a 1)-2*a 2/(3*X a 2))=
      (-2/3)*(X a 0+X a 1-2*X a 2):=by
    linear_combination (norm:=ring_nf) T 0+T 1-2*T 2
  have Gdiff2:E a*(a 0/(3*X a 0)-a 1/(3*X a 1))=(-2/3)*(X a 0-X a 1):=by
    linear_combination (norm:=ring_nf) T 0-T 1
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold blg
    rw [F,G,U]
    simp only [deriv_const,zero_add]
    linear_combination (norm:=ring_nf) -2/(r*scale a*D a)*Gsum
  · unfold blf
    rw [F,G,U,(warp_jet L (radius3 L a) hr).deriv]
    have C: -1/r+2/(r*scale a*D a)*(scale a*D a)/3+
        2/(r*scale a*D a)*(scale a*D a/3)/2=0:=by
      field_simp [hr.ne',(scale_pos ha).ne',(Dpos ha).ne'] <;>ring
    linear_combination (norm:=ring_nf) (1/(r*scale a*D a))*Gsum+C
  · unfold bl1
    rw [F,G]
    simp only [deriv_const,zero_add]
    linear_combination (norm:=ring_nf) sqrt 6/(r*scale a*D a)*Gdiff
  · unfold bl2
    rw [F,G]
    simp only [deriv_const,zero_add]
    linear_combination (norm:=ring_nf) 3*sqrt 2/(r*scale a*D a)*Gdiff2
  · unfold bpsTopological
    rw [Fin.sum_univ_three,ha.sum]
    ring

theorem actual_radius_product {a:ThreeR}(ha:Positive a){L:ℝ}(hl:0<L):
    radius3 L a*radius2Sq L a/L^3=2*prod a/D a:=by
  unfold radius3 radius2Sq E
  have K:=scale_cube ha
  have J0:=J_factor a
  field_simp [hl.ne',(scale_pos ha).ne',(Dpos ha).ne',(Ppos ha).ne']
  have M:scale a^3*J a=1:=by rw [K];field_simp [(Jpos ha).ne']
  rw [J0] at M
  linear_combination (norm:=ring_nf) -M

#print axioms actual_unimodular
#print axioms actual_balance
#print axioms true_sum_balance
#print axioms actual_bps
#print axioms actual_radius_product
end AdS5CFT4.Gauge.TwistedMagnetic.Triangle
