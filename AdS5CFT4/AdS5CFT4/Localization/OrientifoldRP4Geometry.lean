import AdS5CFT4.Localization.CircleImageFlux
/-! Actual spherical equator projective covering and angular measure. -/
noncomputable section
open Real Filter Set Metric MeasureTheory
namespace AdS5CFT4.Localization.OrientifoldRP4Probe
open CircleImageFlux
abbrev S4:=Sphere 5
def anti(s:S4):S4:=⟨-s.val,by
  change dist (-s.val) 0=1
  rw [dist_zero_right,norm_neg,norm_eq_of_mem_sphere s]⟩
theorem anti_inv(s:S4):anti (anti s)=s:=by apply Subtype.ext;simp [anti]
theorem free(s:S4):anti s≠s:=by
  intro H
  have E:-s.val=s.val:=congrArg Subtype.val H
  have Z:(2:ℝ)•s.val=0:=by
    rw [two_smul]
    calc _ = -s.val+s.val := by rw [E]
         _ = _ := neg_add_cancel _
  have F:s.val=0:=(smul_eq_zero.mp Z).resolve_left (by norm_num)
  have Q:=norm_eq_of_mem_sphere s
  simp [F] at Q
theorem isometry_anti:Isometry anti:=by
  apply Isometry.of_dist_eq
  intro s t
  change dist (-s.val) (-t.val)=dist s.val t.val
  simp
def orbit:Setoid S4 where
  r s t:=s=t∨s=anti t
  iseqv:=⟨fun _↦Or.inl rfl,by
    intro a b H
    rcases H with H|H
    · exact Or.inl H.symm
    · right;rw [H,anti_inv],
    by
      intro a b c H K
      rcases H with H|H <;> rcases K with K|K
      · exact Or.inl (H.trans K)
      · exact Or.inr (H.trans K)
      · exact Or.inr (H.trans (congrArg anti K))
      · exact Or.inl ((H.trans (congrArg anti K)).trans (anti_inv c))⟩
abbrev RP4:=Quotient orbit
def proj(s:S4):RP4:=Quotient.mk _ s
theorem exact_fibres(s t:S4):proj s=proj t↔s=t∨s=anti t:=by
  constructor
  · exact @Quotient.exact _ orbit _ _
  · exact @Quotient.sound _ orbit _ _
theorem two_lifts(s:S4):proj s=proj (anti s)∧s≠anti s:=
  ⟨(exact_fibres s (anti s)).2 (Or.inr (anti_inv s).symm),(free s).symm⟩
def angularRP4:Measure RP4:=(1/2:ENNReal)•Measure.map proj (angular 5)

theorem actual_S4_area:(angular 5).real univ=8*π^2/3:=by
  unfold angular
  rw [Measure.toSphere_real_apply_univ,measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd (k:=2) (show Module.finrank ℝ (Transverse 5)=2*2+1 by simp [Transverse])]
  norm_num [Transverse,Nat.doubleFactorial,ENNReal.toReal_ofReal (by positivity:0≤π^2*8/15)]
  <;>ring
theorem actual_RP4_area:angularRP4.real univ=4*π^2/3:=by
  have M:Measurable proj:=measurable_quotient_mk''
  unfold angularRP4
  simp only [measureReal_def,smul_apply,smul_eq_mul,Measure.map_apply M,
    MeasurableSet.univ,Set.preimage_univ,ENNReal.toReal_mul]
  rw [←measureReal_def,actual_S4_area]
  norm_num
  <;>ring

#print axioms actual_RP4_area
#print axioms two_lifts
end AdS5CFT4.Localization.OrientifoldRP4Probe
