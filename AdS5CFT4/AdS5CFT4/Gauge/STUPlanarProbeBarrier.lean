import AdS5CFT4.Gauge.STUPlanarProbeWZ
/-! True selected grand-canonical potential barrier of the planar
single-R-charge background, from the DBI/WZ square difference,
not a bounce or global charged-brane stability analysis. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUPlanarProbe
open Real
def posRoot(a b:ℝ):ℝ:=(a^2+sqrt (a^4+4*b*a^3))/(2*b)
def negRoot(a b:ℝ):ℝ:=(a^2-sqrt (a^4+4*b*a^3))/(2*b)
theorem root_data {a b:ℝ}(ha:0<a)(hb:0<b):
    0<posRoot a b ∧ negRoot a b<0 ∧
      posRoot a b+negRoot a b=a^2/b ∧
      posRoot a b*negRoot a b= -a^3/b:=by
  have D:0<a^4+4*b*a^3:=by positivity
  have S:(sqrt (a^4+4*b*a^3))^2=a^4+4*b*a^3:=sq_sqrt D.le
  have P:0<sqrt (a^4+4*b*a^3):=sqrt_pos.mpr D
  have Q:a^2<sqrt (a^4+4*b*a^3):=by
    by_contra! H
    have E:=mul_nonneg (sub_nonneg.mpr H) (show 0≤a^2+sqrt (a^4+4*b*a^3) by positivity)
    nlinarith only [E,S,show 0<b*a^3 by positivity]
  unfold posRoot negRoot
  refine ⟨by positivity,div_neg_of_neg_of_pos (sub_neg.mpr Q) (by positivity),?_,?_⟩
  · field_simp [hb.ne'] <;>ring
  · calc
      _=(a^4-(sqrt (a^4+4*b*a^3))^2)/(4*b^2):=by field_simp [hb.ne'] <;>ring
      _=_:=by rw [S];field_simp [hb.ne'] <;>ring
theorem poly_factor {a b:ℝ}(ha:0<a)(hb:0<b)(y:ℝ):
    -b*y^2+a^2*y+a^3=b*(posRoot a b-y)*(y-negRoot a b):=by
  have E:=root_data ha hb
  have S:b*(posRoot a b+negRoot a b)=a^2:=by rw [E.2.2.1];field_simp [hb.ne']
  have P:b*(posRoot a b*negRoot a b)= -a^3:=by rw [E.2.2.2];field_simp [hb.ne']
  linear_combination -y*S+P
theorem positive_root_outside {a b:ℝ}(ha:0<a)(hb:0<b)(hab:b<a):
    a<posRoot a b:=by
  have E:=root_data ha hb
  have Z:=poly_factor ha hb a
  have Q:-b*a^2+a^2*a+a^3>0:=by
    have H:=mul_pos (show 0<2*a-b by linarith) (sq_pos_of_pos ha)
    nlinarith only [H]
  by_contra! H
  have M:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr H))
    (by linarith [E.2.1] : 0≤a-negRoot a b)
  linarith only [Z,Q,M]
theorem E_explicit {q h r:ℝ}(hq:0≤q)(hh:0<h)(hr:0<r):
    grandE q h r=r^2-(μ q h)^2-h^6/((h^2+q)*r^2):=by
  rw [actual_grand_norm hq hh hr,μsq hq hh]
  field_simp [hr.ne',show h^2+q≠0 by positivity] <;>ring
theorem actual_squared_difference {q h r:ℝ}(hq:0≤q)(hh:0<h)(hr:h<r):
    (r^3*sqrt (grandE q h r)-Ct h r)*(r^3*sqrt (grandE q h r)+Ct h r)=
      (r^2-h^2)*(-(μ q h)^2*(r^2)^2+h^4*r^2+h^6):=by
  have P:=timelike_exterior hq hh hr
  have R:0<r:=hh.trans hr
  calc
    _=r^6*grandE q h r-(Ct h r)^2:=by
      rw [show (r^3*sqrt (grandE q h r)-Ct h r)*(r^3*sqrt (grandE q h r)+Ct h r)=
        (r^3*sqrt (grandE q h r))^2-(Ct h r)^2 by ring,mul_pow,sq_sqrt P.le]
      ring
    _=_:=by
      rw [E_explicit hq hh R,μsq hq hh]
      unfold Ct
      field_simp [R.ne',show h^2+q≠0 by positivity] <;>ring
def crossing(q h:ℝ):ℝ:=posRoot (h^2) ((μ q h)^2)
theorem crossing_exterior {q h:ℝ}(hq:0<q)(hh:0<h):
    h^2<crossing q h:=by
  unfold crossing
  have B:0<(μ q h)^2:=by rw [μsq hq.le hh];positivity
  apply positive_root_outside (by positivity) B
  rw [μsq hq.le hh]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [show 0<h^2*h^2 by positivity]
theorem true_crossing {q h T r:ℝ}(hq:0<q)(hh:0<h)(ht:0<T)(hr:h<r):
    (0<potential q h T r ↔ r^2<crossing q h) ∧
    (potential q h T r=0 ↔ r^2=crossing q h) ∧
    (potential q h T r<0 ↔ crossing q h<r^2):=by
  have R:=hh.trans hr
  have P:=timelike_exterior hq.le hh hr
  have H:0<r^2-h^2:=by nlinarith only [mul_pos (sub_pos.mpr hr) (show 0<r+h by positivity)]
  have B:0<(μ q h)^2:=by rw [μsq hq.le hh];positivity
  have A:0<h^2:=by positivity
  have E:=root_data A B
  have V:0<Ct h r:=by unfold Ct;nlinarith only [mul_pos H (show 0<r^2+h^2 by positivity)]
  let U:=r^3*sqrt (grandE q h r)+Ct h r
  have Q:0<U:=by unfold U;positivity [sqrt_pos.mpr P]
  have N:0<r^2-negRoot (h^2) ((μ q h)^2):=by linarith [E.2.1,sq_nonneg r]
  let K:=(r^2-h^2)*(μ q h)^2*(r^2-negRoot (h^2) ((μ q h)^2))
  have KP:0<K:=by unfold K;positivity
  have F:=poly_factor A B (r^2)
  have D:=actual_squared_difference hq.le hh hr
  have M:(r^2-h^2)*(-(μ q h)^2*(r^2)^2+h^4*r^2+h^6)=K*(crossing q h-r^2):=by
    unfold K crossing
    linear_combination (r^2-h^2)*F
  rw [M] at D
  change (r^3*sqrt (grandE q h r)-Ct h r)*U=K*(crossing q h-r^2) at D
  have Z:0<T*K/U:=by positivity
  have W:potential q h T r=(T*K/U)*(crossing q h-r^2):=by
    have D':r^3*sqrt (grandE q h r)-Ct h r=K*(crossing q h-r^2)/U:=(eq_div_iff Q.ne').mpr D
    unfold potential
    rw [D']
    ring
  rw [W]
  constructor
  · rw [mul_pos_iff_of_pos_left Z,sub_pos]
  constructor
  · constructor
    · intro e
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left Z.ne')).symm
    · intro e
      rw [e,sub_self,mul_zero]
  · constructor
    · intro e
      rcases mul_neg_iff.mp e with A|B
      · exact sub_neg.mp A.2
      · exact (Z.not_gt B.1).elim
    · intro e
      exact mul_neg_of_pos_of_neg Z (sub_neg.mpr e)
#print axioms actual_squared_difference
#print axioms true_crossing
end AdS5CFT4.Gauge.STUPlanarProbe
