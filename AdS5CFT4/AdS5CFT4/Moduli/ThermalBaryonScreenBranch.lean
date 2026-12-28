import AdS5CFT4.Moduli.ThermalBaryonCompactRadius
/-! Parameterize the entire allowed selected force-balance branch
by t=sqrt(1-H^4/R^4). The compact interval t_min≤t≤1 includes two
zero-radius endpoints; t=1 is the R→∞ extension. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real Filter Set ThermalSchwinger
open scoped Topology Interval

def branchCos(a t:ℝ):ℝ:=(1-a)/a+(2-t^2)/(4*a*t)
def branchGamma(a t:ℝ):ℝ:=sqrt (1-branchCos a t^2)
def branchZ(t:ℝ):ℝ:=1-t^2
def scaledRadius(L H a t:ℝ):ℝ:=(L^2/H)*sqrt (sqrt (branchZ t))*branchGamma a t*t*
  ∫u in (0:ℝ)..1,radiusKernel (branchZ t) (branchGamma a t) u

theorem minRedshift_square(a:ℝ):
    minRedshift a^2+4*(2*a-1)*minRedshift a=2:=by
  unfold minRedshift
  nlinarith [sq_sqrt (show 0≤4*(2*a-1)^2+2 by positivity)]
theorem minRedshift_lt_one {a:ℝ}(a0:5/8<a):minRedshift a<1:=by
  have E:=minRedshift_square a
  have P:=min_redshift_pos a
  by_contra! H
  nlinarith [mul_nonneg (show 0≤4*(2*a-1) by linarith) (sub_nonneg.mpr H)]

theorem t_pos {a t:ℝ}(T:t∈Icc (minRedshift a) 1):0<t:=(min_redshift_pos a).trans_le T.1
theorem z_range {a t:ℝ}(T:t∈Icc (minRedshift a) 1):branchZ t∈Ico (0:ℝ) 1:=by
  have tp:=t_pos T
  unfold branchZ
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr T.2) (show 0≤1+t by linarith)],by nlinarith [sq_pos_of_pos tp]⟩
theorem branchCos_pos {a t:ℝ}(a0:5/8<a)(a1:a≤1)(T:t∈Icc (minRedshift a) 1):0<branchCos a t:=by
  have ap:0<a:=by linarith
  have tp:=t_pos T
  have A:0<2-t^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr T.2) (show 0≤1+t by linarith)]
  unfold branchCos
  exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr a1) ap.le) (div_pos A (by positivity))

theorem cos_bound_iff {a t:ℝ}(a0:5/8<a)(tp:0<t):
    branchCos a t≤1↔minRedshift a≤t:=by
  have ap:0<a:=by linarith
  have E:branchCos a t=((1-a)*4*t+(2-t^2))/(4*a*t):=by unfold branchCos;field_simp [ap.ne',tp.ne'] <;>ring
  rw [E,div_le_iff₀ (by positivity)]
  have M:=minRedshift_square a
  have Q:=min_redshift_pos a
  constructor
  · intro H
    by_contra! C
    have V:=mul_pos (sub_pos.mpr C) (show 0<minRedshift a+t+4*(2*a-1) by linarith)
    nlinarith
  · intro H
    have V:=mul_nonneg (sub_nonneg.mpr H) (show 0≤minRedshift a+t+4*(2*a-1) by linarith)
    nlinarith

theorem cos_strict {a t:ℝ}(a0:5/8<a)(T:t∈Ioo (minRedshift a) 1):branchCos a t<1:=by
  have ap:0<a:=by linarith
  have tp:0<t:=(min_redshift_pos a).trans T.1
  have E:branchCos a t=((1-a)*4*t+(2-t^2))/(4*a*t):=by unfold branchCos;field_simp [ap.ne',tp.ne'] <;>ring
  rw [E,div_lt_iff₀ (by positivity)]
  have V:=mul_pos (sub_pos.mpr T.1) (show 0<t+minRedshift a+4*(2*a-1) by linarith [min_redshift_pos a])
  nlinarith [minRedshift_square a]

theorem gamma_range {a t:ℝ}(a0:5/8<a)(a1:a≤1)(T:t∈Icc (minRedshift a) 1):branchGamma a t∈Ico (0:ℝ) 1:=by
  have cp:=branchCos_pos a0 a1 T
  have c1:branchCos a t≤1:=(cos_bound_iff a0 (t_pos T)).2 T.1
  unfold branchGamma
  exact ⟨sqrt_nonneg _,by simpa using sqrt_lt_sqrt (show 0≤1-(branchCos a t)^2 by nlinarith [mul_nonneg (sub_nonneg.mpr c1) (show 0≤1+branchCos a t by linarith)]) (show 1-(branchCos a t)^2<1 by nlinarith [sq_pos_of_pos cp])⟩

theorem cos_min {a:ℝ}(a0:5/8<a):branchCos a (minRedshift a)=1:=by
  have ap:0<a:=by linarith
  unfold branchCos
  field_simp [ap.ne',(min_redshift_pos a).ne']
  nlinarith [minRedshift_square a]

theorem gamma_min {a:ℝ}(a0:5/8<a):branchGamma a (minRedshift a)=0:=by
  simp [branchGamma,cos_min a0]

theorem actual_t_map(P:Params){a:ℝ}(a0:5/8<a)(B:ratio P P.R≤maxRatio a):
    let t:=sqrt (1-ratio P P.R)
    t∈Icc (minRedshift a) 1 ∧ t<1 ∧
      branchZ t=ratio P P.R ∧ branchCos a t=requiredAngle P a P.R ∧
      sqrt (sqrt (branchZ t))=P.H/P.R:=by
  dsimp only
  have Z:=ratio_range P P.HR
  have A:0<sqrt (1-ratio P P.R):=sqrt_pos.mpr (sub_pos.mpr Z.2)
  have S:=sq_sqrt (sub_nonneg.mpr Z.2.le)
  have H: minRedshift a≤sqrt (1-ratio P P.R):=(angle_iff_redshift P (by linarith:a>0) P.HR).1
    ((angle_iff_ratio P (by linarith:a>0) P.HR).2 B)
  have C:sqrt (1-ratio P P.R)<1:=by
    simpa using sqrt_lt_sqrt (sub_nonneg.mpr Z.2.le) (show 1-ratio P P.R<1 by linarith [Z.1])
  have E:branchZ (sqrt (1-ratio P P.R))=ratio P P.R:=by unfold branchZ;rw [S];ring
  refine ⟨⟨H,C.le⟩,C,E,?_,?_⟩
  · unfold branchCos requiredAngle forceFactor
    rw [S]
    field_simp [A.ne',show a≠0 by linarith] <;>ring
  · rw [E]
    unfold ratio
    rw [←div_pow,show (P.H/P.R)^4=((P.H/P.R)^2)^2 by ring,sqrt_sq (sq_nonneg _),
      sqrt_sq (by positivity [P.Hp,radius_pos P P.HR])]

theorem actual_selected_radius(P:Params){a:ℝ}(a0:5/8<a)(a1:a≤1)(B:ratio P P.R≤maxRatio a):
    boundaryRadius P (branchGamma a (sqrt (1-ratio P P.R)))=
      scaledRadius P.L P.H a (sqrt (1-ratio P P.R)):=by
  have T:=actual_t_map P a0 B
  dsimp only at T
  rw [compact_boundary_radius P (gamma_range a0 a1 T.1)]
  unfold compactRadius scaledRadius
  rw [T.2.2.2.2,T.2.2.1]
  field_simp [(radius_pos P P.HR).ne',P.Hp.ne'] <;>ring

#print axioms minRedshift_lt_one
#print axioms gamma_range
#print axioms actual_t_map
#print axioms actual_selected_radius
end AdS5CFT4.Moduli.ThermalBaryon
