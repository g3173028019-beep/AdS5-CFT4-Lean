import AdS5CFT4.Gauge.RNScalarHighTPhysical
/-! All positive-temperature equal-charge RN 20' compact static form,
not merely the weak-charge e<1 patch. With e=a²L²/(3H⁶), the full
nonextremal interval is 0≤e<2. Factor the black weight exactly.
The genuine 20' electric coupling q²=4/3 makes its compact potential
strictly decreasing with charge, with a uniform quantitative margin.
This is an input to a true variational crossing, not itself a mode
attainment or QNM theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set AdS5CFT4.Gauge.RNScalar

def den(e z:ℝ):ℝ:=1+z-e*z^2
def gap(E:ℝ):ℝ:=1-E/2
def p(e x:ℝ):ℝ:=x*blackWeight e x
def v(e z:ℝ):ℝ:=4*((1+e)*z-2*e*z^2-e*(1-z)/den e z)
def boundConstant(E:ℝ):ℝ:=4*(1+1/(gap E)^2)
def density(e x y dy:ℝ):ℝ:=p e x*dy^2+x*v e (x^2)*y^2

theorem zsq_half {z:ℝ}(hz:z∈Icc (0:ℝ) 1):z^2≤(1+z)/2:=by
  have P:=mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  nlinarith

theorem den_upper {e z:ℝ}(e0:0≤e):den e z≤1+z:=by
  unfold den;exact sub_le_self _ (mul_nonneg e0 (sq_nonneg _))

theorem den_lower {E e z:ℝ}(E0:0≤E)(eE:e≤E)(hz:z∈Icc (0:ℝ) 1):
    gap E*(1+z)≤den e z:=by
  unfold gap den
  have P:=mul_le_mul_of_nonneg_right eE (sq_nonneg z)
  have Q:=mul_le_mul_of_nonneg_left (zsq_half hz) E0
  nlinarith

theorem den_positive {e z:ℝ}(e0:0≤e)(e2:e<2)(hz:z∈Icc (0:ℝ) 1):
    0<den e z:=by
  have G:0<gap e:=by unfold gap;linarith
  exact (mul_pos G (by linarith [hz.1])).trans_le (den_lower e0 le_rfl hz)

theorem factorBlack(e x:ℝ):blackWeight e x=(1-x^2)*den e (x^2):=by
  unfold blackWeight den;ring

theorem full_black_positive {e x:ℝ}(e0:0≤e)(e2:e<2)(hx:x∈Ioo (0:ℝ) 1):
    0<blackWeight e x:=by
  have Z:x^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]⟩
  rw [factorBlack]
  exact mul_pos (by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]) (den_positive e0 e2 Z)

theorem physical_density_all {e x:ℝ}(e0:0≤e)(e2:e<2)(hx:x∈Ioo (0:ℝ) 1)(y dy:ℝ):
    chargeDensity e diagonalCharge x y dy=density e x y dy:=by
  have Z:x^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]⟩
  have B:=den_positive e0 e2 Z
  have F:0<1-x^2:=by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]
  unfold chargeDensity density p v
  rw [diagonal_charge_sq,factorBlack]
  field_simp [B.ne',F.ne']
  ring

theorem p_lower {E e x:ℝ}(E0:0≤E)(eE:e≤E)(hx:x∈Icc (0:ℝ) 1):
    gap E*neutralP x≤p e x:=by
  have Z:x^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  have A:=mul_le_mul_of_nonneg_left (den_lower E0 eE Z)
    (show 0≤x*(1-x^2) from mul_nonneg hx.1 (sub_nonneg.mpr Z.2))
  unfold p neutralP
  rw [factorBlack]
  nlinarith [A]

theorem p_diff {e1 e2 x:ℝ}(he:e1≤e2)(hx:x∈Icc (0:ℝ) 1):
    0≤p e1 x-p e2 x ∧ p e1 x-p e2 x≤(e2-e1)*neutralP x/2:=by
  have Z:x^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  have F:0≤x*(1-x^2):=mul_nonneg hx.1 (sub_nonneg.mpr Z.2)
  have E:p e1 x-p e2 x=(e2-e1)*(x*(1-x^2))*x^4:=by unfold p blackWeight;ring
  rw [E]
  refine ⟨by positivity,?_⟩
  have B:=mul_le_mul_of_nonneg_left (zsq_half Z) (mul_nonneg (sub_nonneg.mpr he) F)
  unfold neutralP
  nlinarith [B]

theorem v_difference {e1 e2 z:ℝ}(e10:0≤e1)(he:e1≤e2)(e22:e2<2)(hz:z∈Icc (0:ℝ) 1):
    v e1 z-v e2 z=4*(e2-e1)*((1-z)*(1+z)/(den e1 z*den e2 z)-z*(1-2*z)):=by
  have B1:=den_positive e10 (he.trans_lt e22) hz
  have B2:=den_positive (e10.trans he) e22 hz
  unfold v
  field_simp [B1.ne',B2.ne']
  unfold den
  ring

theorem baseline_gap {z:ℝ}(hz:z∈Icc (0:ℝ) 1):
    1/8≤(1-z)/(1+z)-z*(1-2*z):=by
  have P:0<1+z:=by linarith [hz.1]
  have E:(1-z)/(1+z)-z*(1-2*z)=((1-z)^2+2*z^3)/(1+z):=by
    field_simp [P.ne'];ring
  have N:1/4≤(1-z)^2+2*z^3:=by
    by_cases h:z≤1/2
    · nlinarith [mul_nonneg (show 0≤(1-z)-1/2 by linarith) (show 0≤(1-z)+1/2 by linarith),
        pow_nonneg hz.1 3]
    · have J:1/2<z:=lt_of_not_ge h
      have K:((1/2:ℝ)^3)≤z^3:=pow_le_pow_left₀ (by norm_num) J.le 3
      nlinarith
  rw [E]
  apply (le_div_iff₀ P).mpr
  linarith [hz.2]

theorem fraction_lower {e1 e2 z:ℝ}(e10:0≤e1)(he:e1≤e2)(e22:e2<2)(hz:z∈Icc (0:ℝ) 1):
    (1-z)/(1+z)≤(1-z)*(1+z)/(den e1 z*den e2 z):=by
  have B1:=den_positive e10 (he.trans_lt e22) hz
  have B2:=den_positive (e10.trans he) e22 hz
  have P:0<1+z:=by linarith [hz.1]
  apply (div_le_div_iff₀ P (mul_pos B1 B2)).mpr
  have W:=mul_le_mul (den_upper (z:=z) e10) (den_upper (z:=z) (e10.trans he)) B2.le P.le
  exact (mul_le_mul_of_nonneg_left W (sub_nonneg.mpr hz.2)).trans (by ring_nf;exact le_rfl)

theorem fraction_upper {E e1 e2 z:ℝ}(e10:0≤e1)(he:e1≤e2)(e2E:e2≤E)(E2:E<2)
    (hz:z∈Icc (0:ℝ) 1):
    (1-z)*(1+z)/(den e1 z*den e2 z)≤1/(gap E)^2:=by
  have E0:=e10.trans (he.trans e2E)
  have G:0<gap E:=by unfold gap;linarith
  have P:0<1+z:=by linarith [hz.1]
  have D1:=den_positive e10 ((he.trans e2E).trans_lt E2) hz
  have D2:=den_positive (e10.trans he) (e2E.trans_lt E2) hz
  have lower:=mul_le_mul (den_lower E0 (he.trans e2E) hz) (den_lower E0 e2E hz)
    (mul_nonneg G.le P.le) D1.le
  apply (div_le_div_iff₀ (mul_pos D1 D2) (sq_pos_of_pos G)).mpr
  have V:(1-z)*(1+z)≤(1+z)^2:=by nlinarith [hz.1,sq_nonneg z]
  have W:=mul_le_mul_of_nonneg_right V (sq_nonneg (gap E))
  nlinarith

theorem v_drop_lower {e1 e2 z:ℝ}(e10:0≤e1)(he:e1≤e2)(e22:e2<2)(hz:z∈Icc (0:ℝ) 1):
    (e2-e1)/2≤v e1 z-v e2 z:=by
  rw [v_difference e10 he e22 hz]
  have A:=baseline_gap hz
  have B:=fraction_lower e10 he e22 hz
  have D:1/8≤(1-z)*(1+z)/(den e1 z*den e2 z)-z*(1-2*z):=by linarith
  have K:=mul_le_mul_of_nonneg_left D (show 0≤4*(e2-e1) by positivity)
  linarith

theorem v_drop_upper {E e1 e2 z:ℝ}(e10:0≤e1)(he:e1≤e2)(e2E:e2≤E)(E2:E<2)
    (hz:z∈Icc (0:ℝ) 1):v e1 z-v e2 z≤(e2-e1)*boundConstant E:=by
  rw [v_difference e10 he (e2E.trans_lt E2) hz]
  have A:=fraction_upper e10 he e2E E2 hz
  have B: -z*(1-2*z)≤1:=by
    have P:=mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
    nlinarith
  have D:(1-z)*(1+z)/(den e1 z*den e2 z)-z*(1-2*z)≤1+1/(gap E)^2:=by linarith
  have K:=mul_le_mul_of_nonneg_left D (show 0≤4*(e2-e1) by positivity)
  unfold boundConstant
  linarith

theorem v_neutral (z:ℝ):v 0 z=4*z:=by unfold v;ring
theorem C_nonneg(E:ℝ):0≤boundConstant E:=by unfold boundConstant;positivity

theorem density_monotone {e1 e2 x:ℝ}(e10:0≤e1)(he:e1≤e2)(e22:e2<2)(hx:x∈Icc (0:ℝ) 1)
    (y dy:ℝ):(e2-e1)/2*x*y^2≤density e1 x y dy-density e2 x y dy:=by
  have z:x^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  have A:=mul_nonneg (p_diff he hx).1 (sq_nonneg dy)
  have B:=mul_le_mul_of_nonneg_right (v_drop_lower e10 he e22 z) (mul_nonneg hx.1 (sq_nonneg y))
  unfold density
  nlinarith [A,B]

theorem density_Lipschitz {E e1 e2 x:ℝ}(e10:0≤e1)(he:e1≤e2)(e2E:e2≤E)(E2:E<2)
    (hx:x∈Icc (0:ℝ) 1)(y dy:ℝ):
    density e1 x y dy-density e2 x y dy≤
      (e2-e1)*(neutralP x*dy^2/2+boundConstant E*x*y^2):=by
  have z:x^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  have A:=mul_le_mul_of_nonneg_right (p_diff he hx).2 (sq_nonneg dy)
  have B:=mul_le_mul_of_nonneg_right (v_drop_upper e10 he e2E E2 z) (mul_nonneg hx.1 (sq_nonneg y))
  unfold density
  nlinarith [A,B]

theorem density_lower {E e x:ℝ}(e0:0≤e)(eE:e≤E)(E2:E<2)(hx:x∈Icc (0:ℝ) 1)(y dy:ℝ):
    gap E*neutralP x*dy^2-2*boundConstant E*x*y^2≤density e x y dy:=by
  have z:x^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  have P:=mul_le_mul_of_nonneg_right (p_lower (e0.trans eE) eE hx) (sq_nonneg dy)
  have V:=v_drop_upper (e10:=le_rfl) (e1:=0) e0 eE E2 z
  rw [v_neutral,sub_zero] at V
  have B: -2*boundConstant E≤v e (x^2):=by nlinarith [mul_nonneg (show 0≤2-e by linarith) (C_nonneg E)]
  have K:=mul_le_mul_of_nonneg_right B (mul_nonneg hx.1 (sq_nonneg y))
  unfold density
  nlinarith [P,K]

#print axioms physical_density_all
#print axioms density_monotone
#print axioms density_Lipschitz
#print axioms density_lower
end AdS5CFT4.Gauge.RNScalar.Threshold
