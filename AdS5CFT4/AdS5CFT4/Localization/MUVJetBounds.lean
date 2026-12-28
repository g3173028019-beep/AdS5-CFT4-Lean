import AdS5CFT4.Localization.MUVKernelNorm
/-! Uniform first-jet envelope for actual weighted kernels; no singular
phase is introduced at a lattice zero. -/
noncomputable section
open Complex Real
namespace AdS5CFT4.Localization.MUV
def jetBound(w:ℕ):ℝ:=3*((w:ℝ)*weightBound w+weightBound (w+1))
theorem jetBound_nonneg(w:ℕ):0 ≤ jetBound w:=by
  unfold jetBound;exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity) (C_nonneg _)) (C_nonneg _))
theorem jet_norm_bound(w:ℕ)(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y)
    (dl dc:ℂ)(DL:‖dl‖≤3*Q m n t x y/y)(DC:‖dc‖≤3*Q m n t x y/y):
    ‖jet w (L m n t x y) dl (chi m n t x y) dc‖≤
      jetBound w/y*Real.exp (-Q m n t x y/2):=by
  let q:=Q m n t x y
  have P:0 ≤ q:=Q_nonneg _ _ _ _ _ T Y
  unfold jet
  rw [norm_mul,Complex.norm_exp,actual_chi]
  simp only [Complex.neg_re,Complex.ofReal_re]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le).trans
  simp only [norm_mul,norm_pow,Complex.norm_natCast,L_norm m n t x y T Y]
  calc
    _≤((w:ℝ)*q^(w-1)*(3*q/y)+q^w*(3*q/y))*Real.exp (-q):=by
      gcongr
    _=(3/y)*((w:ℝ)*(q^w*Real.exp (-q))+q^(w+1)*Real.exp (-q)):=by
      cases w with
      | zero => simp;ring
      | succ w => simp only [Nat.succ_sub_one,pow_succ,Nat.cast_succ];ring
    _≤(3/y)*((w:ℝ)*(weightBound w*Real.exp (-q/2))+weightBound (w+1)*Real.exp (-q/2)):=by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (power_gauss w P) (by positivity)) (power_gauss (w+1) P)) (by positivity)
    _=_:=by unfold jetBound;ring

def jetX(w:ℕ)(m n t x y:ℝ):ℂ:=jet w (L m n t x y) (LX m n t x y) (chi m n t x y) (chiX m n t x y)
def jetY(w:ℕ)(m n t x y:ℝ):ℂ:=jet w (L m n t x y) (LY m n t x y) (chi m n t x y) (chiY m n t x y)

theorem jetX_bound(w:ℕ)(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    ‖jetX w m n t x y‖ ≤ jetBound w/y*Real.exp (-Q m n t x y/2):=by
  have P:=Q_nonneg m n t x y T Y
  apply jet_norm_bound _ _ _ _ _ _ T Y
  · exact (LX_bound _ _ _ _ _ T Y).trans (by gcongr;norm_num)
  · exact (chiX_bound _ _ _ _ _ T Y).trans (by gcongr;norm_num)
theorem jetY_bound(w:ℕ)(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    ‖jetY w m n t x y‖ ≤ jetBound w/y*Real.exp (-Q m n t x y/2):=
  jet_norm_bound _ _ _ _ _ _ T Y _ _ (LY_bound _ _ _ _ _ T Y) (chiY_bound _ _ _ _ _ T Y)

theorem displaced_x(m n x y a:ℝ):
    ‖plus m n x y-plus m n a y‖=|n| * |x-a|:=by
  rw [show plus m n x y-plus m n a y=(n*(x-a):ℝ) by unfold plus; push_cast;ring,
    Complex.norm_real,Real.norm_eq_abs,abs_mul]
theorem displaced_y(m n x y b:ℝ):
    ‖plus m n x y-plus m n x b‖=|n| * |y-b|:=by
  rw [show plus m n x y-plus m n x b=I*(n*(y-b):ℝ) by unfold plus;push_cast;ring,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
theorem half_norm(m n x y:ℝ)(Y:0 < y){p:ℂ}
    (H:‖plus m n x y-p‖≤‖plus m n x y‖/2):‖plus m n x y‖/2≤‖p‖:=by
  have E:=norm_add_le (plus m n x y-p) p
  rw [sub_add_cancel] at E
  linarith

theorem half_x(m n x y a:ℝ)(Y:0 < y)(A:|a-x|<y/2):
    ‖plus m n x y‖/2≤‖plus m n a y‖:=by
  apply half_norm m n x y Y
  rw [displaced_x,abs_sub_comm x a]
  calc
    _≤|n| *(y/2):=mul_le_mul_of_nonneg_left A.le (abs_nonneg _)
    _≤_:=by
      have E:=mul_le_mul_of_nonneg_right (n_norm m n x y Y) (show 0≤y/2 by positivity)
      convert E using 1;field_simp [Y.ne'] <;>ring

theorem half_y(m n x y b:ℝ)(Y:0 < y)(B:|b-y|<y/2):
    ‖plus m n x y‖/2≤‖plus m n x b‖:=by
  apply half_norm m n x y Y
  rw [displaced_y,abs_sub_comm y b]
  calc
    _≤|n| *(y/2):=mul_le_mul_of_nonneg_left B.le (abs_nonneg _)
    _≤_:=by
      have E:=mul_le_mul_of_nonneg_right (n_norm m n x y Y) (show 0≤y/2 by positivity)
      convert E using 1;field_simp [Y.ne'] <;>ring

theorem Q_x_lower(m n t x y a:ℝ)(T:0 ≤ t)(Y:0 < y)(A:|a-x|<y/2):
    Q m n t x y/4≤Q m n t a y:=by
  unfold Q;rw [←plus_sq,←plus_sq]
  have E:=pow_le_pow_left₀ (by positivity:0 ≤ ‖plus m n x y‖/2) (half_x m n x y a Y A) 2
  convert mul_le_mul_of_nonneg_left E (by positivity :0≤π*t/y) using 1 <;>ring

theorem Q_y_lower(m n t x y b:ℝ)(T:0 ≤ t)(Y:0 < y)(B:|b-y|<y/2):
    Q m n t x y/6≤Q m n t x b:=by
  have U:=abs_lt.mp B
  have B0:0 < b:=by linarith
  unfold Q;rw [←plus_sq,←plus_sq]
  have E:=pow_le_pow_left₀ (by positivity:0 ≤ ‖plus m n x y‖/2) (half_y m n x y b Y B) 2
  calc
    _=(π*t/(3*y/2))*(‖plus m n x y‖/2)^2:=by ring
    _≤(π*t/(3*y/2))*‖plus m n x b‖^2:=mul_le_mul_of_nonneg_left E (by positivity)
    _≤_:=by gcongr;linarith

theorem jetX_local(w:ℕ)(m n t x y a:ℝ)(T:0 ≤ t)(Y:0 < y)(A:|a-x|<y/2):
    ‖jetX w m n t a y‖≤(2*jetBound w/y)*Real.exp (-Q m n t x y/12):=by
  apply (jetX_bound w m n t a y T Y).trans
  have P:=Q_nonneg m n t x y T Y
  have E:=Q_x_lower m n t x y a T Y A
  apply mul_le_mul
  · have H:=jetBound_nonneg w;gcongr;linarith
  · rw [Real.exp_le_exp];linarith
  · positivity
  · exact div_nonneg (mul_nonneg (by norm_num) (jetBound_nonneg w)) Y.le

theorem jetY_local(w:ℕ)(m n t x y b:ℝ)(T:0 ≤ t)(Y:0 < y)(B:|b-y|<y/2):
    ‖jetY w m n t x b‖≤(2*jetBound w/y)*Real.exp (-Q m n t x y/12):=by
  have U:=abs_lt.mp B
  have B0:0 < b:=by linarith
  apply (jetY_bound w m n t x b T B0).trans
  apply mul_le_mul
  · calc
      _≤jetBound w/(y/2):=div_le_div_of_nonneg_left (jetBound_nonneg _) (by positivity) (by linarith)
      _=_:=by ring
  · rw [Real.exp_le_exp]; have E:=Q_y_lower m n t x y b T Y B;linarith
  · positivity
  · exact div_nonneg (mul_nonneg (by norm_num) (jetBound_nonneg w)) Y.le

#print axioms jet_norm_bound
#print axioms jetX_local
#print axioms jetY_local
end AdS5CFT4.Localization.MUV
