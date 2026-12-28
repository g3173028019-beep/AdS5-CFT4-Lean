import AdS5CFT4.Gauge.TwistedTriangleAttractor
/-! Independent original 5d STU magnetic Einstein and projected scalar
rows of the positive hyperbolic triangle solution. The varying Cartan
kinetic coefficient X_i⁻² and potential 4 ∑X_i⁻¹/L² are retained, not
replaced with their equal-X origin. Constant scalar derivative terms
are zero. Original Maxwell and CS rows are imported unchanged after
multiplying each Maxwell equation by its constant X_i⁻². -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.Triangle
open Real
open AdS5CFT4.Protected.Cartan
open scoped BigOperators
def S(a:ThreeR):ℝ:=∑i:Fin 3,X a i
def Q(a:ThreeR):ℝ:=∑i:Fin 3,(X a i)^2
def Y(a:ThreeR):ℝ:=∑i:Fin 3,1/X a i
def M(a:ThreeR):ℝ:=∑i:Fin 3,(E a*a i/X a i)^2

theorem S_measure (a:ThreeR):S a=scale a*D a:=by
  rw [S,Fin.sum_univ_three,sum_X]
theorem Y_measure {a:ThreeR}(ha:Positive a):Y a=X a 0*X a 1+X a 0*X a 2+X a 1*X a 2:=by
  have P0:1/X a 0=X a 1*X a 2:=by
    apply (div_eq_iff (Xpos ha 0).ne').mpr
    linear_combination (norm:=ring_nf) -(actual_unimodular ha)
  have P1:1/X a 1=X a 0*X a 2:=by
    apply (div_eq_iff (Xpos ha 1).ne').mpr
    linear_combination (norm:=ring_nf) -(actual_unimodular ha)
  have P2:1/X a 2=X a 0*X a 1:=by
    apply (div_eq_iff (Xpos ha 2).ne').mpr
    linear_combination (norm:=ring_nf) -(actual_unimodular ha)
  rw [Y,Fin.sum_univ_three,P0,P1,P2];ring
theorem true_SQY {a:ThreeR}(ha:Positive a):S a^2=Q a+2*Y a:=by
  rw [Y_measure ha]
  unfold S Q
  simp only [Fin.sum_univ_three];ring
theorem E_measure {a:ThreeR}(ha:Positive a):E a=2*Y a-Q a:=by
  rw [Y_measure ha]
  unfold E Q X
  simp only [Fin.sum_univ_three]
  have B:P a=2*(A a 0*A a 1+A a 0*A a 2+A a 1*A a 2)-
      ((A a 0)^2+(A a 1)^2+(A a 2)^2):=by
    unfold P A b
    have E:a 2=1-a 0-a 1:=by linarith [ha.sum]
    rw [E];ring
  linear_combination (norm:=ring_nf) (scale a)^2*B
theorem actual_electric_weight {a:ThreeR}(ha:Positive a)(i:Fin 3):
    E a*a i/X a i=S a-2*X a i:=by rw [actual_balance ha i,S_measure];unfold X;ring
theorem M_measure {a:ThreeR}(ha:Positive a):M a=4*Q a-S a^2:=by
  unfold M
  simp_rw [actual_electric_weight ha]
  unfold Q S
  simp only [Fin.sum_univ_three];ring

def potential (L:ℝ)(a:ThreeR):ℝ:= -4*Y a/(3*L^2)
def fullEinstein (L l W r y:ℝ)(a:ThreeR):Prop:=
  ∀i j:I,Ric l 0 W r y i j=potential L a*met l 0 W r y i j+
    ∑p:Fin 3,(1/(X a p)^2)*stress l 0 W r y L (a p) i j

theorem true_curvature_balance {a:ThreeR}(ha:Positive a){L:ℝ}(hl:0<L):
    -2/(radius3 L a)^2=potential L a-M a/(6*L^2) ∧
    -1/(radius2Sq L a)=potential L a+M a/(3*L^2):=by
  have H:=true_SQY ha
  have K:=E_measure ha
  rw [M_measure ha]
  unfold radius3 radius2Sq potential
  constructor
  · rw [←S_measure]
    field_simp [hl.ne',show S a≠0 by rw [S_measure];exact mul_ne_zero (scale_pos ha).ne' (Dpos ha).ne']
    linear_combination (norm:=ring_nf) -24*H
  · field_simp [hl.ne',(Epos ha).ne']
    linear_combination (norm:=ring_nf) H-3*K

theorem magnetic_factor {a:ThreeR}(ha:Positive a){L:ℝ}(hl:0<L)(i:Fin 3):
    (1/(X a i)^2)*(L*a i/radius2Sq L a)^2=(E a*a i/X a i)^2/L^2:=by
  unfold radius2Sq
  field_simp [hl.ne',(Epos ha).ne',(Xpos ha i).ne'] <;>ring

theorem actual_original_Einstein {a:ThreeR}(ha:Positive a){L r y:ℝ}(hl:0<L)(hr:0<r)(hy:0<y):
    fullEinstein L (radius3 L a) (radius2Sq L a) r y a:=by
  have hW:=radius2_pos ha hl
  have h3:=radius3_pos ha hl
  obtain ⟨B1,B2⟩:=true_curvature_balance ha hl
  intro i j
  rw [actual_ricci h3 hW hr hy]
  simp_rw [actual_stress hW hy]
  rcases i with i|i
  · simp only [factorRic,matter]
    have H(p:Fin 3):1/(X a p)^2*(-(L*a p/radius2Sq L a)^2/6*
       met (radius3 L a) 0 (radius2Sq L a) r y (.inl i) j)=
       -(E a*a p/X a p)^2/(6*L^2)*met (radius3 L a) 0 (radius2Sq L a) r y (.inl i) j:=by
      have J:=magnetic_factor ha hl p
      linear_combination (norm:=ring_nf) -met (radius3 L a) 0 (radius2Sq L a) r y (.inl i) j/6*J
    simp_rw [H]
    rw [B1]
    unfold M
    rw [Fin.sum_univ_three,Fin.sum_univ_three];ring
  · simp only [factorRic,matter]
    have H(p:Fin 3):1/(X a p)^2*((L*a p/radius2Sq L a)^2/3*
       met (radius3 L a) 0 (radius2Sq L a) r y (.inr i) j)=
       (E a*a p/X a p)^2/(3*L^2)*met (radius3 L a) 0 (radius2Sq L a) r y (.inr i) j:=by
      have J:=magnetic_factor ha hl p
      linear_combination (norm:=ring_nf) met (radius3 L a) 0 (radius2Sq L a) r y (.inr i) j/3*J
    simp_rw [H]
    rw [B2]
    unfold M
    rw [Fin.sum_univ_three,Fin.sum_univ_three];ring

theorem constant_scalar_force {a:ThreeR}(ha:Positive a)(i:Fin 3):
    4/X a i-(E a*a i/X a i)^2=E a:=by
  rw [actual_electric_weight ha,E_measure ha,Y_measure ha]
  unfold S Q
  simp only [Fin.sum_univ_three]
  fin_cases i
  · change 4/X a 0-(X a 0+X a 1+X a 2-2*X a 0)^2=_
    have L0:1/X a 0=X a 1*X a 2:=by
      apply (div_eq_iff (Xpos ha 0).ne').mpr
      linear_combination (norm:=ring_nf) -(actual_unimodular ha)
    rw [show 4/X a 0=4*(1/X a 0) by ring,L0];ring
  · change 4/X a 1-(X a 0+X a 1+X a 2-2*X a 1)^2=_
    have L1:1/X a 1=X a 0*X a 2:=by
      apply (div_eq_iff (Xpos ha 1).ne').mpr
      linear_combination (norm:=ring_nf) -(actual_unimodular ha)
    rw [show 4/X a 1=4*(1/X a 1) by ring,L1];ring
  · change 4/X a 2-(X a 0+X a 1+X a 2-2*X a 2)^2=_
    have L2:1/X a 2=X a 0*X a 1:=by
      apply (div_eq_iff (Xpos ha 2).ne').mpr
      linear_combination (norm:=ring_nf) -(actual_unimodular ha)
    rw [show 4/X a 2=4*(1/X a 2) by ring,L2];ring

#print axioms actual_original_Einstein
#print axioms constant_scalar_force
end AdS5CFT4.Gauge.TwistedMagnetic.Triangle
