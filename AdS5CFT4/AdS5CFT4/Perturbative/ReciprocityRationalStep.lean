import AdS5CFT4.Perturbative.ReciprocityCenteredLog

/-! # Exact rational midpoint comparison.
Approximation A(j)=1/(24j²)−7/(960j⁴) has centered first difference
matching the two logarithm-deficit terms, with a nonnegative rational
difference uniformly bounded at seventh order. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Reciprocity
open Real
set_option linter.unusedSimpArgs false

def approx (j : ℝ) := 1/(24*j^2)-7/(960*j^4)
def approxDiff (y : ℝ) := approx (y-1/2)-approx (y+1/2)
def rho (z : ℝ) := (20-2*z-7*z^2+3*z^3)/(960*(1-z)^4)

theorem rho_bound (z:ℝ) (h0:0≤z) (h1:z≤1/4) :
    0≤rho z ∧ rho z≤1/4 := by
  have z2:z^2≤1/16:=by have :=pow_le_pow_left₀ h0 h1 2;norm_num at this;exact this
  have z3:z^3≤1/64:=by have :=pow_le_pow_left₀ h0 h1 3;norm_num at this;exact this
  have den:(3/4:ℝ)^4≤(1-z)^4:=pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have H:0<1-z:=by linarith
  have D:0<960*(1-z)^4:=mul_pos (by norm_num) (pow_pos H _)
  unfold rho
  refine ⟨div_nonneg (by nlinarith only [h0,h1,z2,(show 0≤z^3 by positivity)]) D.le,(div_le_iff₀ D).mpr ?_⟩
  norm_num at den
  nlinarith only [h0,h1,z2,z3,den,sq_nonneg z]

theorem inv_pow_diff {a b:ℝ} (ha:a≠0) (hb:b≠0) (n:ℕ) :
    1/a^n-1/b^n=(b^n-a^n)/(a*b)^n := by
  rw [mul_pow]
  field_simp [pow_ne_zero n ha,pow_ne_zero n hb] <;> ring

theorem centered_diff_formula (y : ℝ) (h:1≤y) :
    approxDiff y=y/(12*(y^2-1/4)^2)-7*y*(y^2+1/4)/(240*(y^2-1/4)^4) := by
  have A : y-1/2≠0:=by linarith
  have B : y+1/2≠0:=by linarith
  have E2:=inv_pow_diff A B 2
  have E4:=inv_pow_diff A B 4
  rw [show (y-1/2)*(y+1/2)=y^2-1/4 by ring,show (y+1/2)^2-(y-1/2)^2=2*y by ring] at E2
  rw [show (y-1/2)*(y+1/2)=y^2-1/4 by ring,
      show (y+1/2)^4-(y-1/2)^4=4*y*(y^2+1/4) by ring] at E4
  calc
    _=1/24*(1/(y-1/2)^2-1/(y+1/2)^2)-7/960*(1/(y-1/2)^4-1/(y+1/2)^4):=by
      unfold approxDiff approx
      simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
      ring
    _=_ := by rw [E2,E4];simp only [div_eq_mul_inv,mul_inv_rev];ring

-- Abstract nondimensional rational identity; all denominators are simple
-- atoms before substituting z=1/(4y²).
theorem rho_formula (z:ℝ) (h0:z≠0) (h1:1-z≠0) :
    (1/(4*z))^2/12+(1/(4*z))/80-(1/(4*z))^2/(12*(1-z)^2)+
       7*(1/(4*z))*(1+z)/(240*(1-z)^4)=rho z := by
  unfold rho
  field_simp [h0,h1]
  ring

theorem exact_rational_step (y:ℝ) (h:1≤y) :
    shortStep y-approxDiff y=rho (1/(4*y^2))/y^7 := by
  have Y:0<y:=by linarith
  let z:=1/(4*y^2)
  have Z:0<z:=by dsimp [z];positivity
  have N:0<1-z:=by dsimp [z];rw [sub_pos];apply (div_lt_one (by positivity)).mpr;nlinarith
  have E:y^2-1/4=y^2*(1-z):=by dsimp [z];field_simp [Y.ne']
  have F:y^2+1/4=y^2*(1+z):=by dsimp [z];field_simp [Y.ne']
  have G:y^2=1/(4*z):=by dsimp [z];field_simp [Y.ne']
  apply (eq_div_iff (pow_ne_zero _ Y.ne')).mpr
  calc
    _=y^4/12+y^2/80-y^4/(12*(1-z)^2)+7*y^2*(1+z)/(240*(1-z)^4) := by
      rw [centered_diff_formula y h,E,F,shortStep]
      field_simp [Y.ne',N.ne']
      ring
    _=rho z := by
      rw [show y^4=(y^2)^2 by ring,G]
      exact rho_formula z Z.ne' N.ne'

theorem step_bound (y:ℝ) (h:1≤y) :
    0≤gap y-approxDiff y ∧ gap y-approxDiff y≤1/y^7 := by
  have Y:0<y:=by linarith
  have h1:1/(4*y^2)≤1/4:=(div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have H:=rho_bound _ (by positivity) h1
  have A:=gap_bound y h
  have E:=exact_rational_step y h
  have B:0≤shortStep y-approxDiff y ∧ shortStep y-approxDiff y≤(1/4)/y^7 := by
    rw [E]
    exact ⟨div_nonneg H.1 (by positivity),div_le_div_of_nonneg_right H.2 (by positivity)⟩
  refine ⟨by linarith [A.1,B.1],?_⟩
  calc
    gap y-approxDiff y≤1/(336*y^7)+(1/4)/y^7:=by linarith [A.2,B.2]
    _≤1/y^7:=by
      rw [show 1/(336*y^7)+(1/4)/y^7=(1/336+1/4)/y^7 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

def tail (j:ℝ) := 1/j^6

/-- The sixth-order error envelope has a difference that dominates the
seventh-order local remainder, allowing a true tail bound by monotonicity. -/
theorem tail_step (y:ℝ) (h:1≤y) :
    1/y^7≤tail (y-1/2)-tail (y+1/2) := by
  have Y:0<y:=by linarith
  have P:0<y-1/2:=by linarith
  have Q:0<y+1/2:=by linarith
  let D:=y^2-1/4
  have Hd:0<D:=by dsimp [D];nlinarith
  have Dle:D≤y^2:=by dsimp [D];linarith
  have E:tail (y-1/2)-tail (y+1/2)=(6*y^5+5*y^3+3*y/8)/D^6 := by
    unfold tail
    rw [inv_pow_diff P.ne' Q.ne' 6,show (y-1/2)*(y+1/2)=D by dsimp [D];ring]
    congr 1;ring

  rw [E]
  calc
    1/y^7≤6*y^5/(y^2)^6:=by
      rw [show 6*y^5/(y^2)^6=6/y^7 by field_simp [Y.ne']]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _≤6*y^5/D^6:=div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ Hd.le Dle _)
    _≤(6*y^5+5*y^3+3*y/8)/D^6:=div_le_div_of_nonneg_right (by nlinarith only [show 0≤y^3 by positivity, Y.le]) (by positivity)

end AdS5CFT4.Perturbative.Reciprocity
#print axioms AdS5CFT4.Perturbative.Reciprocity.step_bound
#print axioms AdS5CFT4.Perturbative.Reciprocity.tail_step
