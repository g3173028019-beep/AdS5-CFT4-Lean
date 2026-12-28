import AdS5CFT4.Localization.OrientifoldFluxDictionary
/-! # Pfaffian probe: actual projective S³ volume and classical D3 mass
Selected D3 wrapping an RP³ in RP⁵, at the center of global AdS₅,
zero worldvolume flux. Existence in the SO(2n) O3⁻ sector (both
discrete torsions absent) and the brane/cohomology dictionary are
physical inputs (Witten hep-th/9805112). The pulled-back usual C₄
has no component with a time and three internal tangent indices in
this static gauge, so vanishes for this selected ansatz.
This determines the classical DBI weight with effective shifted N5,
not the full quantum protected dimension from the classical action.
-/
noncomputable section
open Real Metric Set MeasureTheory Matrix
namespace AdS5CFT4.Localization.OrientifoldRP3Probe
open CircleImageFlux
abbrev S3:=Sphere 4
def anti(s:S3):S3:=⟨-s.val,by
  change dist (-s.val) 0=1
  rw [dist_zero_right,norm_neg,norm_eq_of_mem_sphere s]⟩
theorem anti_inv(s:S3):anti (anti s)=s:=by apply Subtype.ext;simp [anti]
theorem free(s:S3):anti s≠s:=by
  intro H
  have E:-s.val=s.val:=congrArg Subtype.val H
  have Z:(2:ℝ)•s.val=0:=by
    rw [two_smul]
    calc _ = -s.val+s.val := by rw [E]
         _ = _ := neg_add_cancel _
  have F:s.val=0:=(smul_eq_zero.mp Z).resolve_left (by norm_num)
  have Q:=norm_eq_of_mem_sphere s
  simp [F] at Q
def orbit:Setoid S3 where
  r s t:=s=t∨s=anti t
  iseqv:=⟨fun _↦Or.inl rfl,by
    intro a b H;rcases H with H|H
    · exact Or.inl H.symm
    · right;rw [H,anti_inv],
    by
      intro a b c H K
      rcases H with H|H <;> rcases K with K|K
      · exact Or.inl (H.trans K)
      · exact Or.inr (H.trans K)
      · exact Or.inr (H.trans (congrArg anti K))
      · exact Or.inl ((H.trans (congrArg anti K)).trans (anti_inv c))⟩
abbrev RP3:=Quotient orbit
def proj(s:S3):RP3:=Quotient.mk _ s
theorem fibres(s t:S3):proj s=proj t↔s=t∨s=anti t:=by
  constructor
  · exact @Quotient.exact _ orbit _ _
  · exact @Quotient.sound _ orbit _ _
theorem two_lifts(s:S3):proj s=proj (anti s)∧s≠anti s:=
  ⟨(fibres s (anti s)).2 (Or.inr (anti_inv s).symm),(free s).symm⟩
theorem anti_orientation:
    (- (1:Matrix (Fin 4) (Fin 4) ℝ)).det=1∧
    (- (1:Matrix (Fin 5) (Fin 5) ℝ)).det= -1:=by
  rw [Matrix.det_neg,Matrix.det_neg,Matrix.det_one,Matrix.det_one]
  norm_num
def angularRP3:Measure RP3:=(1/2:ENNReal)•Measure.map proj (angular 4)
theorem measured_S3:(angular 4).real univ=2*π^2:=by
  unfold angular
  rw [Measure.toSphere_real_apply_univ,measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k:=2) (show Module.finrank ℝ (Transverse 4)=2*2 by simp [Transverse])]
  norm_num [Transverse,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^2/2)]
  <;>ring
theorem actual_RP3_area:angularRP3.real univ=π^2:=by
  have M:Measurable proj:=measurable_quotient_mk''
  unfold angularRP3
  simp only [measureReal_def,smul_apply,smul_eq_mul,Measure.map_apply M,MeasurableSet.univ,
    Set.preimage_univ,ENNReal.toReal_mul]
  rw [←measureReal_def,measured_S3]
  norm_num
  <;>ring

/-- Actual local tangent Gram in dimensionless global time at the
AdS center with a unit orthonormal spherical frame. -/
def induced(L:ℝ)(v:Fin 3→Transverse 4):Matrix (Fin 1⊕Fin 3) (Fin 1⊕Fin 3) ℝ:=
  Matrix.fromBlocks (-(L^2) • (1:Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (L^2 • CircleImageFlux.gram v)
theorem actual_density{L:ℝ}(L0:0<L)(v:Fin 3→Transverse 4)(V:CircleImageFlux.gram v=1):
    sqrt (-(induced L v).det)=L^4:=by
  rw [induced,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_smul,V,Matrix.det_one,Matrix.det_one]
  simp
  rw [show L^2*(L^2)^3=(L^4)^2 by ring,sqrt_sq (by positivity)]

def classicalEnergy(L gs α:ℝ)(v:Fin 3→Transverse 4):ℝ:=
  ∫_:RP3,sqrt (-(induced L v).det)/((2*π)^3*gs*α^2) ∂angularRP3
theorem actual_mass{L gs α r N5:ℝ}(L0:0<L)(G:0<gs)(A:0<α)(r0:0<r)
    (v:Fin 3→Transverse 4)(V:CircleImageFlux.gram v=1)
    (F:OrientifoldFluxDictionary.measuredFlux gs 1 (L^4) r r0=(2*π)^4*α^2*N5):
    classicalEnergy L gs α v=N5:=by
  have C:L^4=8*π*gs*α^2*N5:=(OrientifoldFluxDictionary.flux_radius G r0 1 (L^4) N5).mp F
  unfold classicalEnergy
  rw [actual_density L0 v V,integral_const,smul_eq_mul,actual_RP3_area,C]
  field_simp [G.ne',A.ne',Real.pi_ne_zero]
  <;>ring

/-- Classical N5=n−1/4 from the given O3⁻ flux; exact Gaussian
Pfaffian has protected degree n. The finite additive difference
is displayed rather than falsely attributed to classical DBI. -/
theorem shifted_gap{L gs α r:ℝ}(L0:0<L)(G:0<gs)(A:0<α)(r0:0<r)
    (v:Fin 3→Transverse 4)(V:CircleImageFlux.gram v=1)(n:ℕ)
    (F:OrientifoldFluxDictionary.measuredFlux gs 1 (L^4) r r0=
      (2*π)^4*α^2*OrientifoldFluxDictionary.shiftedFlux .negative n):
    (n:ℝ)-classicalEnergy L gs α v=1/4:=by
  rw [actual_mass L0 G A r0 v V F]
  unfold OrientifoldFluxDictionary.shiftedFlux OrientifoldFluxDictionary.charge
  ring
#print axioms actual_RP3_area
#print axioms actual_density
#print axioms actual_mass
#print axioms shifted_gap
end AdS5CFT4.Localization.OrientifoldRP3Probe
