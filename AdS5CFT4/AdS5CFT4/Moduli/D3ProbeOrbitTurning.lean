import AdS5CFT4.Moduli.D3ProbeOrbitDynamics
/-! Exact turning structure of the true massive D3 DBI first
integral. This is a classification of allowed radii and turning
points, not of global solutions reaching the source. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real

def turningPolynomial(L e j x:ℝ):ℝ:=radialA e*x^2-j^2*x+radialC L e
def discriminant(L e j:ℝ):ℝ:=j^4-4*radialA e*radialC L e
theorem radialA_pos {e:ℝ}(ep:0<e):0<radialA e:=by unfold radialA;positivity
theorem radialC_pos {e L:ℝ}(ep:0<e)(Lp:0<L):0<radialC L e:=by unfold radialC;positivity

theorem actual_turning_polynomial {L e j r:ℝ}(rp:0<r):
    r^4*radialNumerator L e j r=turningPolynomial L e j (r^2):=by
  unfold radialNumerator turningPolynomial
  field_simp [rp.ne']

theorem actual_turning_zero {L r u w:ℝ}(rp:0<r)(phys:0<branch L r u w):
    turningPolynomial L (energy L r u w) (angularP L r u w) (r^2)=0 ↔ u=0:=by
  rw [←actual_turning_polynomial rp,←physical_first_integral rp phys]
  have h:0<gamma L r u w:=inv_pos.mpr (sqrt_pos.mpr phys)
  constructor
  · intro he
    rcases mul_eq_zero.mp he with h0|h0
    · exact False.elim ((pow_ne_zero _ rp.ne') h0)
    rcases mul_eq_zero.mp h0 with h0|h0
    · exact False.elim ((pow_ne_zero _ h.ne') h0)
    exact sq_eq_zero_iff.mp h0
  · rintro rfl;ring

theorem completed_square (L e j x:ℝ):
    4*radialA e*turningPolynomial L e j x=(2*radialA e*x-j^2)^2-discriminant L e j:=by
  unfold turningPolynomial discriminant;ring

theorem no_turning {L e j:ℝ}(ep:0<e)(hd:discriminant L e j<0)(x:ℝ):
    0<turningPolynomial L e j x:=by
  have h:=completed_square L e j x
  have hp:0<4*radialA e:=mul_pos (by norm_num) (radialA_pos ep)
  by_contra! hn
  have H:=mul_nonpos_of_nonneg_of_nonpos hp.le hn
  rw [h] at H
  linarith [sq_nonneg (2*radialA e*x-j^2)]

def turningLower(L e j:ℝ):ℝ:=(j^2-sqrt (discriminant L e j))/(2*radialA e)
def turningUpper(L e j:ℝ):ℝ:=(j^2+sqrt (discriminant L e j))/(2*radialA e)

theorem positive_turning_roots {L e j:ℝ}(ep:0<e)(Lp:0<L)(hd:0≤discriminant L e j):
    0<turningLower L e j ∧ 0<turningUpper L e j:=by
  have A:=radialA_pos ep
  have C:=radialC_pos ep Lp
  have H:discriminant L e j<j^4:=by unfold discriminant;linarith [mul_pos A C]
  have S:sqrt (discriminant L e j)<j^2:=by
    have hs:=sqrt_lt_sqrt hd H
    have he:sqrt (j^4)=j^2:=by rw [show j^4=(j^2)^2 by ring,sqrt_sq (sq_nonneg j)]
    rw [he] at hs;exact hs
  constructor
  · exact div_pos (sub_pos.mpr S) (by positivity)
  · unfold turningUpper
    apply div_pos _ (by positivity)
    linarith [sqrt_nonneg (discriminant L e j)]

theorem factor_turning {L e j:ℝ}(ep:0<e)(hd:0≤discriminant L e j)(x:ℝ):
    turningPolynomial L e j x=radialA e*(x-turningLower L e j)*(x-turningUpper L e j):=by
  have hs:sqrt (discriminant L e j)^2=j^4-4*radialA e*radialC L e:=sq_sqrt hd
  unfold turningPolynomial turningLower turningUpper
  field_simp [(radialA_pos ep).ne']
  linear_combination hs

theorem double_turning {L e j:ℝ}(ep:0<e)(Lp:0<L)(hd:discriminant L e j=0):
    0<turningUpper L e j ∧ turningLower L e j=turningUpper L e j ∧
    ∀x:ℝ,0≤turningPolynomial L e j x ∧
      (turningPolynomial L e j x=0 ↔ x=turningUpper L e j):=by
  have h:=positive_turning_roots ep Lp hd.ge
  have he:turningLower L e j=turningUpper L e j:=by simp [turningLower,turningUpper,hd]
  refine ⟨h.2,he,?_⟩
  intro x
  rw [factor_turning ep hd.ge,he]
  have H:radialA e*(x-turningUpper L e j)*(x-turningUpper L e j)=radialA e*(x-turningUpper L e j)^2:=by ring
  rw [H]
  constructor
  · exact mul_nonneg (radialA_pos ep).le (sq_nonneg _)
  · rw [mul_eq_zero,sq_eq_zero_iff,sub_eq_zero]
    simp [(radialA_pos ep).ne']

theorem distinct_turning {L e j:ℝ}(ep:0<e)(Lp:0<L)(hd:0<discriminant L e j):
    0<turningLower L e j ∧ turningLower L e j<turningUpper L e j ∧
    ∀x:ℝ,(turningPolynomial L e j x=0 ↔ x=turningLower L e j ∨ x=turningUpper L e j) ∧
      (turningPolynomial L e j x<0 ↔ turningLower L e j<x ∧ x<turningUpper L e j):=by
  have A:=radialA_pos ep
  have hpos:=positive_turning_roots ep Lp hd.le
  have hlt:turningLower L e j<turningUpper L e j:=by
    unfold turningLower turningUpper
    exact div_lt_div_of_pos_right (by linarith [sqrt_pos.mpr hd]) (by positivity)
  refine ⟨hpos.1,hlt,?_⟩
  intro x
  rw [factor_turning ep hd.le, mul_assoc]
  constructor
  · rw [mul_eq_zero]
    simp [A.ne',mul_eq_zero,sub_eq_zero]
  · rw [mul_neg_iff]
    simp only [A, true_and, not_lt_of_ge A.le, false_and, or_false]
    rw [mul_neg_iff]
    constructor
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact ⟨sub_pos.mp h1,sub_neg.mp h2⟩
      · exfalso;linarith
    · intro h
      exact Or.inl ⟨sub_pos.mpr h.1,sub_neg.mpr h.2⟩
#print axioms actual_turning_zero
#print axioms double_turning
#print axioms distinct_turning
end AdS5CFT4.Moduli.ProbeOrbit
