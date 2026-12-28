import AdS5CFT4.Gauge.VaidyaNullCongruence
/-! The actual marginally outer trapped planar tube in the smooth
positive-mass solution. Its radius and causal signature follow from
the previously checked null expansions and original metric; area
increase and the local trapping-tube balance law follow from the
actual mass flux and nonaffinity temperature. Not an event-horizon
teleology or an operational Hawking-state temperature claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real AdS5CFT4.Moduli.Black Ix
def trappingRadius (m:ℝ):ℝ:=sqrt (sqrt m)
theorem radius_pos {m:ℝ} (mp:0<m):0<trappingRadius m:=sqrt_pos.mpr (sqrt_pos.mpr mp)
theorem radius_sq (m:ℝ):trappingRadius m^2=sqrt m:=sq_sqrt (sqrt_nonneg m)
theorem radius_four {m:ℝ} (mp:0<m):trappingRadius m^4=m:=by
  rw [show trappingRadius m^4=(trappingRadius m^2)^2 by ring,radius_sq,sq_sqrt mp.le]
theorem horizon_jet {m:ℝ→ℝ} {t d:ℝ} (mp:0<m t) (D:HasDerivAt m d t):
    HasDerivAt (fun s=>trappingRadius (m s)) (d/(4*(trappingRadius (m t))^3)) t:=by
  have A:=D.sqrt mp.ne'
  have B:=A.sqrt (sqrt_pos.mpr mp).ne'
  apply B.congr_deriv
  change d/(2*sqrt (m t))/(2*trappingRadius (m t))=d/(4*trappingRadius (m t)^3)
  rw [←radius_sq]
  field_simp [(radius_pos mp).ne'] <;>ring
theorem lapse_factor {L r m:ℝ} (hr:0<r):
    f L m r=(r^4-m)/(L^2*r^2):=by unfold f;field_simp [hr.ne'] <;>ring
theorem marginal_radius_iff {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (mp:0<m t) (D:HasDerivAt m (d t) t):
    expansion L m (outCov L m) t r=0 ↔ r=trappingRadius (m t):=by
  rw [(actual_expansions hl hr D).1,lapse_factor hr]
  constructor
  · intro E
    have V:r^4=m t:=by field_simp [hl.ne',hr.ne'] at E;linarith
    apply (pow_left_inj₀ hr.le (radius_pos mp).le (by decide : (4:ℕ)≠0)).mp
    rw [radius_four mp,V]
  · intro E
    rw [E,radius_four mp,sub_self,zero_div,mul_zero,zero_div]
theorem outer_untrapped {L r t:ℝ} (hl:0<L) {m d:ℝ→ℝ}
    (mp:0<m t) (D:HasDerivAt m (d t) t) (R:trappingRadius (m t)<r):
    0<expansion L m (outCov L m) t r ∧ expansion L m (inCov L m) t r<0:=by
  have hr:0<r:=(radius_pos mp).trans R
  rw [(actual_expansions hl hr D).1,(actual_expansions hl hr D).2,lapse_factor hr]
  have H:(trappingRadius (m t))^4<r^4:=pow_lt_pow_left₀ R (radius_pos mp).le (by decide)
  rw [radius_four mp] at H
  constructor
  · positivity [sub_pos.mpr H]
  · exact div_neg_of_neg_of_pos (by norm_num) hr
theorem actual_horizon_lapse {L m:ℝ} (mp:0<m):
    f L m (trappingRadius m)=0:=by rw [lapse_factor (radius_pos mp),radius_four mp,sub_self,zero_div]
theorem horizon_radial_slope {L m:ℝ} (mp:0<m):
    fr L m (trappingRadius m)=4*trappingRadius m/L^2:=by
  let H:=trappingRadius m
  have h4:H^4=m:=radius_four mp
  have hp:0<H:=radius_pos mp
  change (2*H+2*m/H^3)/L^2=4*H/L^2
  rw [←h4]
  field_simp [hp.ne'] <;>ring 
def tubeTangent (speed:ℝ):Ix→ℝ | v=>1 | Ix.r=>speed | x _=>0
theorem actual_tube_signature {L m:ℝ} (mp:0<m) (d:ℝ):
    pair (metric L (trappingRadius m) (f L m (trappingRadius m)))
      (tubeTangent (d/(4*trappingRadius m^3))) (tubeTangent (d/(4*trappingRadius m^3)))=
      d/(2*trappingRadius m^3):=by
  rw [actual_horizon_lapse mp]
  simp [pair,sum5,metric,tubeTangent]
  ring
def trappingEntropy (L G m:ℝ):ℝ:=(trappingRadius m/L)^3/(4*G)
def trappingTemperature (L m:ℝ):ℝ:=fr L m (trappingRadius m)/(4*Real.pi)
theorem trapping_T {L m:ℝ} (mp:0<m):trappingTemperature L m=trappingRadius m/(Real.pi*L^2):=by
  unfold trappingTemperature
  rw [horizon_radial_slope mp];ring
theorem trapping_entropy_jet {L G:ℝ} (hl:0<L) {m:ℝ→ℝ} {t d:ℝ} (mp:0<m t) (D:HasDerivAt m d t):
    HasDerivAt (fun s=>trappingEntropy L G (m s)) (3*d/(16*G*L^3*trappingRadius (m t))) t:=by
  apply ((((horizon_jet mp D).div_const L).pow 3).div_const (4*G)).congr_deriv
  simp only [div_pow]
  field_simp [hl.ne',(radius_pos mp).ne'] <;>ring
theorem local_trapping_first_law {L G r:ℝ} (hl:0<L) (hg:0<G) (hr:0<r) {m:ℝ→ℝ} {t d:ℝ}
    (mp:0<m t) (D:HasDerivAt m d t):
    HasDerivAt (fun s=>energyDensity L G (m s))
      (trappingTemperature L (m t)*deriv (fun s=>trappingEntropy L G (m s)) t) t ∧
    trappingTemperature L (m t)*deriv (fun s=>trappingEntropy L G (m s)) t=incomingPower L G d r ∧
    (0≤d→0≤deriv (fun s=>trappingEntropy L G (m s)) t):=by
  have E:=trapping_entropy_jet (G:=G) hl mp D
  have F:=energy_density_jet hl hr G D
  rw [E.deriv,trapping_T mp,radial_power hl hr]
  have A:trappingRadius (m t)/(Real.pi*L^2)*(3*d/(16*G*L^3*trappingRadius (m t)))=energyDensity L G d:=by
    unfold energyDensity
    field_simp [hl.ne',hg.ne',Real.pi_ne_zero,(radius_pos mp).ne']
    <;>ring
  rw [A]
  refine ⟨?_,rfl,?_⟩
  · rw [radial_power hl hr] at F;exact F
  · intro dp;positivity [radius_pos mp]
#print axioms horizon_jet
#print axioms marginal_radius_iff
#print axioms actual_tube_signature
#print axioms local_trapping_first_law
end AdS5CFT4.Gauge.Vaidya
