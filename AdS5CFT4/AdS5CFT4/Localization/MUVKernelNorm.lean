import AdS5CFT4.Localization.MUVKernel
/-! All weighted kernels admit a common integrable radial Gaussian
majorant without dividing by a possible lattice zero or phase. -/
noncomputable section
open Complex Real
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.MUV
def R(m n x y:ℝ):ℝ:=(m+n*x)^2+(n*y)^2
def Q(m n t x y:ℝ):ℝ:=π*t/y*R m n x y

theorem minus_conj(m n x y:ℝ):minus m n x y=star (plus m n x y):=by
  unfold plus minus; simp [Complex.star_def, map_add,map_mul,Complex.conj_ofReal,Complex.conj_I];ring
theorem plus_sq(m n x y:ℝ):‖plus m n x y‖^2=R m n x y:=by
  rw [←Complex.normSq_eq_norm_sq]
  unfold plus R
  simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;>ring
theorem minus_norm(m n x y:ℝ):‖minus m n x y‖=‖plus m n x y‖:=by
  rw [minus_conj];simp
theorem actual_chi(m n t x y:ℝ):chi m n t x y=(Q m n t x y:ℂ):=by
  unfold chi;rw [mul_assoc,minus_conj];change scale t y*(plus m n x y*conj (plus m n x y))=_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,plus_sq]
  unfold scale Q;push_cast;rfl
theorem R_nonneg(m n x y:ℝ):0 ≤ R m n x y:=by unfold R;positivity
theorem Q_nonneg(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):0 ≤ Q m n t x y:=by unfold Q;exact mul_nonneg (by positivity) (R_nonneg _ _ _ _)
theorem scale_norm(t y:ℝ)(T:0 ≤ t)(Y:0 < y):‖scale t y‖=π*t/y:=by
  unfold scale;rw [←Complex.ofReal_mul,←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
theorem L_norm(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):‖L m n t x y‖=Q m n t x y:=by
  unfold L
  rw [norm_mul,norm_pow,scale_norm t y T Y,minus_norm,plus_sq]
  rfl
theorem chi_norm(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):‖chi m n t x y‖=Q m n t x y:=by
  rw [actual_chi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Q_nonneg _ _ _ _ _ T Y)]
theorem cell_norm(w:ℕ)(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    ‖cell w m n t x y‖=Q m n t x y^w*Real.exp (-Q m n t x y):=by
  unfold cell;rw [norm_mul,norm_pow,L_norm m n t x y T Y,Complex.norm_exp,actual_chi]
  simp

/-- Actual exponential moment bound, uniformly valid at the origin. -/
theorem power_gauss(w:ℕ){r:ℝ}(R0:0 ≤ r):
    r^w*Real.exp (-r) ≤ 2^w*(w.factorial:ℝ)*Real.exp (-r/2):=by
  have E:=Real.pow_div_factorial_le_exp (r/2) (show 0 ≤ r/2 from by positivity) w
  have F:= (div_le_iff₀ (show 0 < (w.factorial:ℝ) by exact_mod_cast Nat.factorial_pos w)).1 E
  rw [div_pow] at F
  have H: r^w≤(2:ℝ)^w*w.factorial*Real.exp (r/2):=by
    have := (div_le_iff₀ (by positivity:(0:ℝ)<2^w)).1 F
    nlinarith
  calc
    _≤(2^w*(w.factorial:ℝ)*Real.exp (r/2))*Real.exp (-r):=
         mul_le_mul_of_nonneg_right H (by positivity)
    _=_:=by rw [mul_assoc,←Real.exp_add]; congr 1;ring

def weightBound(w:ℕ):ℝ:=2^w*w.factorial
theorem C_nonneg(w:ℕ):0 ≤ weightBound w:=by unfold weightBound;positivity
theorem envelope(w:ℕ)(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    ‖cell w m n t x y‖ ≤ weightBound w*Real.exp (-Q m n t x y/2):=by
  rw [cell_norm w m n t x y T Y]
  exact power_gauss w (Q_nonneg _ _ _ _ _ T Y)

theorem n_norm(m n x y:ℝ)(Y:0 < y): |n| ≤ ‖plus m n x y‖/y:=by
  apply (le_div_iff₀ Y).2
  calc
    _=|n*y|:=by rw [abs_mul,abs_of_pos Y]
    _≤_:=?_
  
  have A:=Complex.abs_im_le_norm (plus m n x y)
  have B:(plus m n x y).im=n*y:=by unfold plus;simp [Complex.add_im,Complex.mul_im]
  rwa [B] at A

theorem basic_product(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    (π*t/y)* |n| *‖plus m n x y‖ ≤ Q m n t x y/y:=by
  calc _≤(π*t/y)*(‖plus m n x y‖/y)*‖plus m n x y‖:=by
         gcongr;exact n_norm m n x y Y
       _=_:=by unfold Q;rw [←plus_sq];ring

theorem LX_bound(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    ‖LX m n t x y‖≤2*Q m n t x y/y:=by
  unfold LX
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,scale_norm t y T Y,Complex.norm_real,Real.norm_eq_abs,minus_norm]
  have E:=mul_le_mul_of_nonneg_left (basic_product m n t x y T Y) (by norm_num:0≤(2:ℝ))
  convert E using 1 <;>ring

theorem chiX_bound(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    ‖chiX m n t x y‖≤2*Q m n t x y/y:=by
  unfold chiX
  rw [norm_mul,norm_mul,scale_norm t y T Y,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤(π*t/y)* |n| *(‖plus m n x y‖+‖minus m n x y‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _≤_:=by rw [minus_norm];have E:=mul_le_mul_of_nonneg_left (basic_product m n t x y T Y) (by norm_num:0≤(2:ℝ));convert E using 1 <;>ring

theorem LY_bound(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    ‖LY m n t x y‖≤3*Q m n t x y/y:=by
  unfold LY
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_neg,L_norm m n t x y T Y,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Y,
    norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,scale_norm t y T Y,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,minus_norm]
  have E:=basic_product m n t x y T Y
  have H:=add_le_add_left (mul_le_mul_of_nonneg_left E (by norm_num:0≤(2:ℝ))) (Q m n t x y/y)
  convert H using 1 <;>ring

theorem chiY_bound(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    ‖chiY m n t x y‖≤3*Q m n t x y/y:=by
  unfold chiY
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_neg,chi_norm m n t x y T Y,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Y,
    norm_mul,norm_mul,norm_mul,scale_norm t y T Y,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤Q m n t x y/y+π*t/y* |n| *(‖minus m n x y‖+‖plus m n x y‖):=by
      gcongr;exact norm_sub_le _ _
    _≤_:=by rw [minus_norm];have E:=basic_product m n t x y T Y
            have H:=add_le_add_left (mul_le_mul_of_nonneg_left E (by norm_num:0≤(2:ℝ))) (Q m n t x y/y)
            convert H using 1 <;>ring

#print axioms envelope
#print axioms LX_bound
#print axioms chiY_bound
end AdS5CFT4.Localization.MUV
