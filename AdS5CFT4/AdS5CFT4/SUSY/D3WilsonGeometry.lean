import AdS5CFT4.SUSY.D3WilsonFixedCharge
/-! The normalized source electric D3 κ on a regular physical
AdS₂×S² coordinate chart. Re-use the actual induced determinant,
including all warp factors; the reduced Clifford numerator is
the explicit source law, not a new assumption of stationarity. -/
noncomputable section
open Real Set
namespace AdS5CFT4.SUSY.D5Wilson
open AdS5CFT4.Localization.WilsonD3

def d3Geom(a b u θ:ℝ):ℝ:=sqrt (a*b)*cosh u^2*sinh u^2*sin θ
def d3Physical(a b u θ α:ℝ)(v:V):V:=
 -(((sqrt (-(wrapped a b u θ (α*sqrt (a*b)*cosh u^2)).det):ℂ)⁻¹) •
   ((d3Geom a b u θ:ℂ) • positiveD3 α v))
theorem d3_geom_pos{a b u θ:ℝ}(ha:0<a)(hb:0<b)(hu:0<u)(ht:0<θ)(hp:θ<π):
 0<d3Geom a b u θ:=by
 unfold d3Geom
 exact mul_pos (mul_pos (mul_pos (sqrt_pos.mpr (mul_pos ha hb)) (pow_pos (cosh_pos _) _))
  (pow_pos (sinh_pos_iff.mpr hu) _)) (sin_pos_of_pos_of_lt_pi ht hp)

theorem physical_density_D3{a b u θ α:ℝ}(ha:0<a)(hb:0<b)(hu:0<u)(ht:0<θ)(hp:θ<π)
 (he:|α|<1):
 sqrt (-(wrapped a b u θ (α*sqrt (a*b)*cosh u^2)).det)=d3Geom a b u θ*electricNorm α:=by
 have S:sqrt (a*b)^2=a*b:=sq_sqrt (by positivity)
 have EN:electricNorm α^2=1-α^2:=by
  unfold electricNorm
  have h:= abs_lt.mp he
  apply sq_sqrt
  nlinarith [mul_nonneg (show 0≤1-α by linarith) (show 0≤1+α by linarith)]
 have E:-(wrapped a b u θ (α*sqrt (a*b)*cosh u^2)).det=
     (d3Geom a b u θ*electricNorm α)^2:=by
  rw [determinant,d3Geom]
  simp only [mul_pow,S,EN]
  ring
 rw [E,sqrt_sq (mul_nonneg (d3_geom_pos ha hb hu ht hp).le (norm_pos he).le)]

theorem d3_actual_normalization{a b u θ α:ℝ}(ha:0<a)(hb:0<b)(hu:0<u)(ht:0<θ)(hp:θ<π)
 (he:|α|<1)(v:V):d3Physical a b u θ α v=kappaD3 α v:=by
 have g:(d3Geom a b u θ:ℂ)≠0:=by exact_mod_cast (d3_geom_pos ha hb hu ht hp).ne'
 have n:(electricNorm α:ℂ)≠0:=by exact_mod_cast (norm_pos he).ne'
 rw [d3Physical,physical_density_D3 ha hb hu ht hp he,kappaD3,smul_smul]
 congr 2
 push_cast
 field_simp [g,n]

theorem d3_physical_fixed_charge{a b u θ k:ℝ}(ha:0<a)(hb:0<b)(hu:0<u)(ht:0<θ)(hp:θ<π)
 (hk:0<k)(v:V)(hv:v≠0)(H:admissible v):
 d3Physical a b u θ (field u k) (hrot u v)= -(hrot u v)↔sinh u=k∧Q v=v:=by
 have E:|field u k|<1:=abs_lt.mpr (electric_on_shell hu hk).1
 rw [d3_actual_normalization ha hb hu ht hp E,symmetric_fixed_charge hu hk v hv H]

#print axioms physical_density_D3
#print axioms d3_physical_fixed_charge
end AdS5CFT4.SUSY.D5Wilson
