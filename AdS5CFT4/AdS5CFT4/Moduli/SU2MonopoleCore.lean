import AdS5CFT4.Moduli.SU2MonopoleProfiles
/-! Uniform near-core estimates of actual Cartesian PS fields.
Both the Higgs and gauge potential tend continuously to zero at the
origin with no radial directional dependence. Higher-order smooth
extension is a separate issue; the energy/flux proof needs only these
bounds and the punctured-space Bogomolny equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Set Filter
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)
open scoped Topology

theorem numerator_upper {z:ℝ}(zp:0≤z):
    z*cosh z-sinh z≤z^2/2*sinh z:=by
  let f:=fun x:ℝ=>x^2/2*sinh x-(x*cosh x-sinh x)
  have d(x:ℝ):HasDerivAt f (x^2/2*cosh x) x:=by
    apply (((((hasDerivAt_pow 2 x).div_const 2).mul (hasDerivAt_sinh x)).sub
      (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)))).congr_deriv
    simp only [id_eq];ring
  have inc:MonotoneOn f (Ici (0:ℝ)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x _;exact (d x).continuousAt.continuousWithinAt
    · intro x _;exact (d x).differentiableAt.differentiableWithinAt
    · intro x hx;rw [(d x).deriv];positivity [cosh_pos x]
  have e:=inc (show (0:ℝ)∈Ici 0 from by simp) zp zp
  simpa [f,sub_nonneg] using e

theorem cosh_upper {z:ℝ}(zp:0≤z):cosh z-1≤z*sinh z:=by
  let f:=fun x:ℝ=>x*sinh x-(cosh x-1)
  have d(x:ℝ):HasDerivAt f (x*cosh x) x:=by
    apply (((hasDerivAt_id x).mul (hasDerivAt_sinh x)).sub ((hasDerivAt_cosh x).sub_const 1)).congr_deriv
    simp only [id_eq];ring
  have inc:MonotoneOn f (Ici (0:ℝ)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x _;exact (d x).continuousAt.continuousWithinAt
    · intro x _;exact (d x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx':0<x:=by rwa [interior_Ici] at hx
      rw [(d x).deriv];positivity [cosh_pos x]
  have e:=inc (show (0:ℝ)∈Ici 0 from by simp) zp zp
  simpa [f,sub_nonneg] using e

theorem PSH_core_bound {v r:ℝ}(vp:0<v)(rp:0<r):PSH v r≤v^2*r/2:=by
  have s:=sinh_pos_iff.mpr (mul_pos vp rp)
  have e:PSH v r=(v*r*cosh (v*r)-sinh (v*r))/(r*sinh (v*r)):=by
    unfold PSH;field_simp [rp.ne',s.ne'];ring
  rw [e]
  apply (div_le_iff₀ (mul_pos rp s)).mpr
  convert numerator_upper (mul_pos vp rp).le using 1
  ring
theorem gauge_core_bound {v r:ℝ}(vp:0<v)(rp:0<r):gaugeProfile (PSK v) r≤v*sinh (v*r):=by
  have zp:=mul_pos vp rp
  have s:=sinh_pos_iff.mpr zp
  have zle:=self_le_sinh_iff.mpr zp.le
  have c:0≤cosh (v*r)-1:=sub_nonneg.mpr (one_le_cosh _)
  have n:=scalar_numerator_nonneg zp.le
  have j:1-PSK v r≤cosh (v*r)-1:=by
    unfold PSK
    apply (sub_le_iff_le_add).mpr
    have e:(sinh (v*r)-v*r)/sinh (v*r)≤cosh (v*r)-1:=by
      apply (div_le_iff₀ s).mpr
      have a:=mul_le_mul_of_nonneg_right zle c
      nlinarith
    linarith
  unfold gaugeProfile
  apply (div_le_iff₀ rp).mpr
  have h:=j.trans (cosh_upper zp.le)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h
theorem normal_abs_le {x:Vec}(xp:x≠0)(i:Fin 3):|normal x i|≤1:=by
  have e:=normalized xp
  unfold AdS5CFT4.Moduli.D3BornInfeld.sq dot at e
  fin_cases i
  · change |normal x 0|≤1
    nlinarith [sq_abs (normal x 0),sq_nonneg (normal x 1),sq_nonneg (normal x 2),abs_nonneg (normal x 0)]
  · change |normal x 1|≤1
    nlinarith [sq_abs (normal x 1),sq_nonneg (normal x 0),sq_nonneg (normal x 2),abs_nonneg (normal x 1)]
  · change |normal x 2|≤1
    nlinarith [sq_abs (normal x 2),sq_nonneg (normal x 0),sq_nonneg (normal x 1),abs_nonneg (normal x 2)]
theorem core_scalar_field {x:Vec}{v:ℝ}(vp:0<v)(xp:x≠0)(a:Fin 3):
    |actualPhi (PSH v) x a|≤v^2*radius x/2:=by
  have rp:=radius_pos xp
  unfold actualPhi
  rw [abs_mul,abs_of_nonneg (PSH_nonneg vp rp)]
  have h:=mul_le_mul_of_nonneg_left (normal_abs_le xp a) (PSH_nonneg vp rp)
  rw [mul_one] at h
  exact h.trans (PSH_core_bound vp rp)
theorem unit_cross_bound {x:Vec}(xp:x≠0)(i a:Fin 3):|cross (basis i) (normal x) a|≤1:=by
  fin_cases i<;>fin_cases a<;>norm_num [cross,basis,δ]<;>try assumption
  all_goals first | exact normal_abs_le xp _ | norm_num
theorem core_gauge_field {x:Vec}{v:ℝ}(vp:0<v)(xp:x≠0)(i a:Fin 3):
    |actualA (PSK v) x i a|≤v*sinh (v*radius x):=by
  have rp:=radius_pos xp
  have p:0≤gaugeProfile (PSK v) (radius x):=div_nonneg (sub_nonneg.mpr (PSK_le_one vp rp)) rp.le
  unfold actualA aForm
  rw [abs_mul,abs_of_nonneg p]
  have e:=mul_le_mul_of_nonneg_left (unit_cross_bound xp i a) p
  rw [mul_one] at e
  exact e.trans (gauge_core_bound vp rp)
#print axioms core_scalar_field
#print axioms core_gauge_field
end AdS5CFT4.Moduli.SU2Monopole
