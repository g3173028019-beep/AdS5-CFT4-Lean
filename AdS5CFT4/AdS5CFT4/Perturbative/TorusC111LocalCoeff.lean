import AdS5CFT4.Perturbative.TorusC111CoeffBounds
/-! Direct local denominator comparison on coordinate intervals
of radius y/2. The bounds are uniform over all integer momenta. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real Set

theorem realD_x_local(m n x y t:ℝ)(hy:0<y)(ht:t∈Ioo (x-y/2) (x+y/2)):
    realD m n x y≤4*realD m n t y:=by
  have A:|t-x|≤y/2:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have B:((t-x)^2)≤(y/2)^2:=by
    rw [←sq_abs (t-x)]
    exact pow_le_pow_left₀ (abs_nonneg _) A 2
  have C:=mul_le_mul_of_nonneg_left B (sq_nonneg m)
  unfold realD
  nlinarith [sq_nonneg ((m*t+n)+m*(t-x)),sq_nonneg (m*y),sq_nonneg (m*t+n)]

theorem realD_y_local(m n x y t:ℝ)(hy:0<y)(ht:t∈Ioo (y/2) (3*y/2)):
    realD m n x y≤4*realD m n x t:=by
  have T:0<t:=by linarith [ht.1]
  have A:y≤2*t:=by linarith [ht.1]
  have B:=pow_le_pow_left₀ hy.le A 2
  have C:=mul_le_mul_of_nonneg_left B (sq_nonneg m)
  unfold realD
  nlinarith [sq_nonneg (m*x+n)]

def localCoeffSize(y:ℝ):ℝ:=6+12/y+336/y^2

theorem localCoeffSize_nonneg(y:ℝ)(hy:0<y):0≤localCoeffSize y:=by unfold localCoeffSize;positivity

theorem coeff_local_bound(m n x y t u:ℝ)(hy:0<y)(H:0<realD m n x y)
    (Dl:realD m n x y≤4*realD m n t u)(hlo:y/2≤u)(hhi:u≤3*y/2):
    coeffXY m n t u≤6*coeffXY m n x y:=by
  have L:0<realD m n t u:=by linarith
  have A:0<y/2:=by positivity
  unfold coeffXY
  calc
    _≤(3*y/2)/(Real.pi*realD m n t u):=div_le_div_of_nonneg_right hhi (by positivity)
    _≤(3*y/2)/(Real.pi*(realD m n x y/4)):=by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      linarith
    _=_:=by field_simp [H.ne',Real.pi_ne_zero] <;> ring

theorem all_coeff_local_bound(m n x y t u:ℝ)(hy:0<y)(H:0<realD m n x y)
    (Dl:realD m n x y≤4*realD m n t u)(hlo:y/2≤u)(hhi:u≤3*y/2):
    |coeffXY m n t u|≤localCoeffSize y*coeffXY m n x y ∧
    |coeffX m n t u|≤localCoeffSize y*coeffXY m n x y ∧
    |coeffY m n t u|≤localCoeffSize y*coeffXY m n x y ∧
    |coeffXX m n t u|≤localCoeffSize y*coeffXY m n x y ∧
    |coeffYY m n t u|≤localCoeffSize y*coeffXY m n x y:=by
  have U:0<u:=by linarith
  have L:0<realD m n t u:=by linarith
  let G:=coeffXY m n x y
  let V:=coeffXY m n t u
  let M:=localCoeffSize y
  have G0:0≤G:=coeff_nonneg m n x y hy
  have V0:0≤V:=coeff_nonneg m n t u U
  have G6:V≤6*G:=coeff_local_bound m n x y t u hy H Dl hlo hhi
  have M6:6≤M:=by unfold M localCoeffSize;nlinarith [show 0≤12/y by positivity,show 0≤336/y^2 by positivity]
  have M12:12/y≤M:=by unfold M localCoeffSize;nlinarith [show 0≤336/y^2 by positivity]
  have M336:336/y^2≤M:=by unfold M localCoeffSize;nlinarith [show 0≤12/y by positivity]
  have B:=coeff_scaled_abs_bounds m n t u U L
  have firstBound(v:ℝ)(h:u*|v|≤V):|v|≤M*G:=by
    calc
      _≤V/u:=(le_div_iff₀ U).2 (by simpa [mul_comm] using h)
      _≤(6*G)/u:=div_le_div_of_nonneg_right G6 U.le
      _≤(6*G)/(y/2):=div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _=(12/y)*G:=by field_simp [hy.ne'] <;> ring
      _≤M*G:=mul_le_mul_of_nonneg_right M12 G0
  have secondBound(v:ℝ)(h:u^2*|v|≤14*V):|v|≤M*G:=by
    calc
      _≤(14*V)/(u^2):=(le_div_iff₀ (sq_pos_of_pos U)).2 (by simpa [mul_comm] using h)
      _≤(14*(6*G))/(u^2):=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left G6 (by norm_num)) (by positivity)
      _≤(14*(6*G))/((y/2)^2):=div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by positivity) hlo 2)
      _=(336/y^2)*G:=by field_simp [hy.ne'] <;> ring
      _≤M*G:=mul_le_mul_of_nonneg_right M336 G0
  exact ⟨(abs_of_nonneg V0).trans_le (G6.trans (mul_le_mul_of_nonneg_right M6 G0)),
    firstBound _ B.1,firstBound _ B.2.1,
    secondBound _ (B.2.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) V0)),
    secondBound _ B.2.2.2⟩

#print axioms realD_x_local
#print axioms realD_y_local
#print axioms all_coeff_local_bound
end AdS5CFT4.Perturbative.Torus
