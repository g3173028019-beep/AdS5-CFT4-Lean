import AdS5CFT4.SUSY.CrossedDONormalSeedBound
/-! A spin- and dimension-uniform bound of the actual complex crossed
chart by the positive initial ordinary block at a larger crossed
radius b<a. It uses the real Gauss determinant ratio to control the
two products, rather than naively bounding by a possibly cancelled
determinant. This is the key normal-convergence estimate. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Filter Set Blocks MarginalSpin PositiveLightcone
open scoped Topology

lemma actual_wave_linear_floor(h:ℝ)(l:ℕ)(b a:ℝ)(H:0<h)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a):
    b*(lcRealSeed h b*lcRealSeed (h+(l+1:ℕ)) a)≤lcRealWave h (h+(l+1:ℕ)) b a:=by
  let g:=h+(l+1:ℕ)
  have G:0<g:=by dsimp [g];positivity
  have U:=actual_lc_seed_pos h b H B
  have V:=actual_lc_seed_pos g a G A
  have Q:0≤b/a:=div_nonneg B.1.le A.1.le
  have N:b/a≤1:=(div_le_one A.1).mpr BA.le
  have K:(b/a)^(l+1)≤b/a:=by rw [pow_succ];exact mul_le_of_le_one_left Q (pow_le_one₀ Q N)
  have E:=(actual_seed_spin_ratio h b a l H B A BA.le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right K U.le) V.le)
  have J:(1-b/a)*(lcRealSeed h b*lcRealSeed g a)≤
      lcRealSeed h b*lcRealSeed g a-lcRealSeed g b*lcRealSeed h a:=by linarith only [E]
  have D:0<a-b:=sub_pos.mpr BA
  unfold lcRealWave
  calc
    _=b*a/(a-b)*((1-b/a)*(lcRealSeed h b*lcRealSeed g a)):=by
      field_simp [D.ne',A.1.ne']
      ring
    _≤_:=mul_le_mul_of_nonneg_left J (div_nonneg (mul_nonneg B.1.le A.1.le) D.le)

def normalConstant(δ a m b:ℝ):ℝ:=((1-a)/a)^δ*((1+b)/m)^δ*(2*a/(a-b))

theorem actual_crossed_chart_uniform_wave_bound(δ h:ℝ)(l:ℕ)(a r t m b:ℝ)
    (D:0≤δ)(H:0<h)(P:0<r)(M:0<m)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a)
    (z:ℂ)(Z:z∈chartRegion r t m b):
    ‖crossedChart δ (h+(l+1:ℕ)) h a r t z‖≤normalConstant δ a m b*lcRealWave h (h+(l+1:ℕ)) b a:=by
  let g:=h+(l+1:ℕ)
  have G:0<g:=by dsimp [g];positivity
  have N:1-z≠0:=norm_pos_iff.mp (M.trans Z.1)
  have Fu:=actual_lc_seed_pos h b H B
  have Fv:=actual_lc_seed_pos g a G A
  have X:=actual_lc_seed_pos h a H A
  have Y:=actual_lc_seed_pos g b G B
  have S:‖seed 0 0 (g:ℂ) (a:ℂ)‖=lcRealSeed g a:=by rw [←actual_lc_seed g a G A,Complex.norm_real,Real.norm_of_nonneg Fv.le]
  have T:‖seed 0 0 (h:ℂ) (a:ℂ)‖=lcRealSeed h a:=by rw [←actual_lc_seed h a H A,Complex.norm_real,Real.norm_of_nonneg X.le]
  have U:=actual_seed_chart_modulus_bound h r t b H P B z Z.2.1.le N
  have V:=actual_seed_chart_modulus_bound g r t b G P B z Z.2.1.le N
  have E:=actual_seed_spin_ratio h b a l H B A BA.le
  have Q:(b/a)^(l+1)≤1:=pow_le_one₀ (div_nonneg B.1.le A.1.le) ((div_le_one A.1).mpr BA.le)
  have K:lcRealSeed g b*lcRealSeed h a≤lcRealSeed h b*lcRealSeed g a:=
    E.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left Fu.le Q) Fv.le)
  have J:‖seed 0 0 (g:ℂ) (a:ℂ)*seedChart h r t z-seed 0 0 (h:ℂ) (a:ℂ)*seedChart g r t z‖≤
      2*(lcRealSeed h b*lcRealSeed g a):=by
    calc
      _≤‖seed 0 0 (g:ℂ) (a:ℂ)*seedChart h r t z‖+
          ‖seed 0 0 (h:ℂ) (a:ℂ)*seedChart g r t z‖:=norm_sub_le _ _
      _≤lcRealSeed g a*lcRealSeed h b+lcRealSeed h a*lcRealSeed g b:=by
        rw [norm_mul,norm_mul,S,T]
        exact add_le_add (mul_le_mul_of_nonneg_left U Fv.le) (mul_le_mul_of_nonneg_left V X.le)
      _≤_:=by linarith only [K]
  have L:‖LorentzInversion.basePower δ a‖=((1-a)/a)^δ:=by
    rw [LorentzInversion.base_real A.1 A.2,Complex.norm_real,Real.norm_of_nonneg (rpow_nonneg (div_nonneg (sub_nonneg.mpr A.2.le) A.1.le) _)]
  have W:=actual_power_chart_modulus_bound δ r t m b D P M B.2 z Z
  have C:=actual_pref_modulus_bound a b B.1 BA z Z.2.1.le
  have A1:0≤((1-a)/a)^δ:=rpow_nonneg (div_nonneg (sub_nonneg.mpr A.2.le) A.1.le) _
  have A2:0≤((1+b)/m)^δ:=rpow_nonneg (by positivity [B.1]) _
  have A3:0≤a*b/(a-b):=div_nonneg (mul_nonneg A.1.le B.1.le) (sub_nonneg.mpr BA.le)
  have F:=actual_wave_linear_floor h l b a H B A BA
  unfold crossedChart normalConstant
  rw [norm_mul,norm_mul,norm_mul,L]
  calc
    _≤((1-a)/a)^δ*((1+b)/m)^δ*(a*b/(a-b))*(2*(lcRealSeed h b*lcRealSeed g a)):=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left W A1) C (norm_nonneg _) (mul_nonneg A1 A2))
        J (norm_nonneg _) (mul_nonneg (mul_nonneg A1 A2) A3)
    _=((1-a)/a)^δ*((1+b)/m)^δ*(2*a/(a-b))*(b*(lcRealSeed h b*lcRealSeed g a)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left F (by positivity [A1,A2,A.1,sub_pos.mpr BA])

#print axioms actual_wave_linear_floor
#print axioms actual_crossed_chart_uniform_wave_bound
end AdS5CFT4.SUSY.CrossedDO
