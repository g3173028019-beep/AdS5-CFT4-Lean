import AdS5CFT4.Gauge.ShearGeometry

/-! # Full symmetric Einstein tensor in the exponential shear chart

The diagonal Einstein anisotropy is not presumed to imply the remaining
equations. We contract the mixed-index Ricci components too: the residual
in the three base directions is quadratic in the shape gradient. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearGeometry
open scoped BigOperators

/-- Independent mixed derivatives of the smooth three-coordinate shape. -/
structure Mixed where
  tu : ℝ
  tz : ℝ
  uz : ℝ

def mix (M : Mixed) (a b : I) : ℝ :=
  if (a=0 ∧ b=3) ∨ (a=3 ∧ b=0) then M.tu else
  if (a=0 ∧ b=4) ∨ (a=4 ∧ b=0) then M.tz else
  if (a=3 ∧ b=4) ∨ (a=4 ∧ b=3) then M.uz else 0

def H (P : Jet) (M : Mixed) (a b i : I) :=
  if a=b then DD P a i else sgn i*mix M a b/2

/-- Product rule for ∂ₐΓⁱⱼₖ in terms of actual logarithmic metric jets. -/
def dGamma (P : Jet) (M : Mixed) (a i j k : I) :=
  (if i=k then H P M a j i else 0) + (if i=j then H P M a k i else 0) -
    (if j=k then (rel P j/rel P i)*
      (H P M a i j + 2*(D P a j-D P a i)*D P i j) else 0)

def rawRicci (P : Jet) (M : Mixed) (j k : I) :=
  (∑ i : I, (dGamma P M i i j k - dGamma P M k i j i)) +
  ∑ i : I, ∑ b : I, (gamma P i j k*gamma P b i b-gamma P b j i*gamma P i k b)

private theorem rel_nz (P : Jet) (hb : P.b≠0) (i : I) : rel P i≠0 := by
  fin_cases i <;> simp [rel,hb]

theorem diag_recovered (P : Jet) (M : Mixed) (hb : P.b≠0) (j : I) :
    rawRicci P M j j=rel P j*ric P j := by
  have e (i : I) : dGamma P M i i j j - dGamma P M j i j i =
      dGammaDiag P i j - DD P j i := by
    by_cases h : i=j
    · subst i; simp [dGamma,dGammaDiag,H,rel_nz P hb]; ring
    · simp [dGamma,dGammaDiag,H,h,Ne.symm h,rel_nz P hb]
  simp only [rawRicci,e,ric,mul_one_div_cancel (rel_nz P hb j),←mul_assoc,one_mul]

set_option maxHeartbeats 1400000 in
theorem offdiag_ric (P : Jet) (M : Mixed) (hb : P.b≠0) (j k : I) (ne : j≠k) :
    rawRicci P M j k = -ph P j*ph P k/2 := by
  fin_cases j <;> fin_cases k <;> first | exact False.elim (ne rfl) | skip
  all_goals norm_num [rawRicci,dGamma,H,mix,gamma,D,DD,rel,sgn,hh,ph,Fin.sum_univ_succ]
  all_goals field_simp [hb] <;> ring

#print axioms offdiag_ric
#print axioms diag_recovered
end AdS5CFT4.Gauge.ShearGeometry
