import AdS5CFT4.Moduli.ThermalBaryonForce
/-! Sharp local junction-admissibility bound of the selected
smeared classical thermal baryon, distinct from stability under
string/worldvolume fluctuations. The exact inequality agrees with
Sfetsos--Siampos arXiv:0807.0236 Eq.(4.10)-(4.11). -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real ThermalSchwinger

theorem ratio_range(P:Params){r:ℝ}(hr:P.H<r):0<ratio P r ∧ ratio P r<1:=by
  have rp:=radius_pos P hr
  unfold ratio
  exact ⟨by positivity [P.Hp],(div_lt_one (by positivity)).2
    (pow_lt_pow_left₀ hr P.Hp.le (by decide:4≠0))⟩

theorem thermal_force_strict(P:Params){r:ℝ}(hr:P.H<r):1<forceFactor P r:=by
  have Z:=ratio_range P hr
  unfold forceFactor
  have S:0<sqrt (1-ratio P r):=sqrt_pos.mpr (by linarith [Z.2])
  have Q:sqrt (1-ratio P r)<1:=by
    simpa using sqrt_lt_sqrt (sub_nonneg.mpr Z.2.le) (show 1-ratio P r<1 by linarith [Z.1])
  rw [lt_div_iff₀ S,one_mul]
  linarith [Z.1]

theorem angle_positive(P:Params){a r:ℝ}(ap:0<a)(a1:a≤1)(hr:P.H<r):
    0<requiredAngle P a r:=by
  unfold requiredAngle
  have F:=thermal_force_strict P hr
  exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr a1) ap.le) (div_pos (by linarith) (by positivity))

theorem bound_angle(P:Params){a r:ℝ}(ap:0<a):
    requiredAngle P a r≤1↔forceFactor P r≤4*(2*a-1):=by
  unfold requiredAngle
  have E:(1-a)/a+forceFactor P r/(4*a)=((1-a)+forceFactor P r/4)/a:=by
    field_simp [ap.ne'] <;>ring
  rw [E,div_le_iff₀ ap]
  constructor <;> intro h <;> linarith

theorem positiveT_min_k(P:Params){N k r v:ℝ}(Np:0<N)(kp:0<k)(hr:P.H<r)
    (balance:netForce P N k r v=0):5*N/8<k:=by
  have E:cosAngle P r v=requiredAngle P (k/N) r:=(actual_balance P Np kp).1 balance
  have B:requiredAngle P (k/N) r≤1:=E ▸ (angle_bounds P hr v).2
  have F:forceFactor P r≤4*(2*(k/N)-1):=(bound_angle P (div_pos kp Np)).1 B
  have H:5/8<k/N:=by linarith [thermal_force_strict P hr]
  linarith [(lt_div_iff₀ Np).1 H]

def minRedshift(a:ℝ):ℝ:=sqrt (4*(2*a-1)^2+2)-2*(2*a-1)
def maxRatio(a:ℝ):ℝ:=1-minRedshift a^2

theorem min_redshift_pos(a:ℝ):0<minRedshift a:=by
  unfold minRedshift
  have E:0≤4*(2*a-1)^2+2:=by positivity
  have S:=sq_sqrt E
  have H:=sqrt_nonneg (4*(2*a-1)^2+2)
  by_contra! C
  nlinarith

theorem angle_iff_redshift(P:Params){a r:ℝ}(ap:0<a)(hr:P.H<r):
    requiredAngle P a r≤1↔minRedshift a≤sqrt (1-ratio P r):=by
  have Z:=ratio_range P hr
  have t:0<sqrt (1-ratio P r):=sqrt_pos.mpr (sub_pos.mpr Z.2)
  have T:=sq_sqrt (sub_nonneg.mpr Z.2.le)
  rw [bound_angle P ap]
  unfold forceFactor minRedshift
  rw [div_le_iff₀ t]
  have S:0<sqrt (4*(2*a-1)^2+2):=sqrt_pos.mpr (by positivity)
  have E:=sq_sqrt (show 0≤4*(2*a-1)^2+2 by positivity)
  constructor
  · intro H
    have B:0≤sqrt (1-ratio P r)+2*(2*a-1):=by
      have A:0<4*(2*a-1)*sqrt (1-ratio P r):=by linarith [Z.1]
      have F:= (mul_pos_iff_of_pos_right t).1 A
      linarith
    have Q:(sqrt (4*(2*a-1)^2+2))^2≤(sqrt (1-ratio P r)+2*(2*a-1))^2:=by nlinarith
    have R: sqrt (4*(2*a-1)^2+2)≤sqrt (1-ratio P r)+2*(2*a-1):=
      (sq_le_sq₀ S.le B).1 Q
    linarith
  · intro H
    have B:0≤sqrt (1-ratio P r)+2*(2*a-1):=by linarith
    have Q:(sqrt (4*(2*a-1)^2+2))^2≤(sqrt (1-ratio P r)+2*(2*a-1))^2:=
      (sq_le_sq₀ S.le B).2 (by linarith)
    nlinarith

theorem angle_iff_ratio(P:Params){a r:ℝ}(ap:0<a)(hr:P.H<r):
    requiredAngle P a r≤1↔ratio P r≤maxRatio a:=by
  have Z:=ratio_range P hr
  rw [angle_iff_redshift P ap hr,←sq_le_sq₀ (min_redshift_pos a).le (sqrt_nonneg _),
    sq_sqrt (sub_nonneg.mpr Z.2.le)]
  unfold maxRatio
  constructor <;> intro h <;> linarith

theorem local_junction_iff(P:Params){N k r:ℝ}(Np:0<N)(kp:0<k)(kN:k≤N)(hr:P.H<r):
    (∃v:ℝ,0≤v ∧ netForce P N k r v=0)↔ratio P r≤maxRatio (k/N):=by
  have ap:=div_pos kp Np
  have a1:k/N≤1:=(div_le_one Np).2 kN
  rw [←angle_iff_ratio P ap hr]
  simp_rw [actual_balance P Np kp]
  constructor
  · rintro ⟨v,_,E⟩
    rw [←E]
    exact (angle_bounds P hr v).2
  · intro c1
    exact angular_force_realized P hr (angle_positive P ap a1 hr) c1

theorem all_strings_ratio:maxRatio 1= -9+4*sqrt 6:=by
  unfold maxRatio minRedshift
  norm_num
  nlinarith [sq_sqrt (by norm_num:0≤(6:ℝ))]

#print axioms positiveT_min_k
#print axioms angle_iff_ratio
#print axioms local_junction_iff
#print axioms all_strings_ratio
end AdS5CFT4.Moduli.ThermalBaryon
