import AdS5CFT4.Localization.InstantonChi
import AdS5CFT4.Localization.InstantonChiRadial
/-! # From the rank-dependent SU(N) instanton integral to the round angular measure
Haar polar decomposition of the actual six-real-dimensional χ integral
uses the *same* surface measure used in the D3 five-form flux calculation.
The k=1 collective-coordinate prescription is an input; sphere uniformity,
rank weight, and elimination of the size dependence are not. -/
open Real MeasureTheory Set Metric
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.InstantonChiSphere
open AdS5CFT4.Moduli InstantonChi InstantonChiRadial
local instance : IsFiniteMeasure sphereMeasure := inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))
def flat (n:ℕ) (ρ:ℝ) (v:D3Transverse):ℝ :=
  64^n*(extra n v).re*exp (-(2*ρ^2)*‖v‖^2)
theorem positive_weight (n:ℕ) (ρ:ℝ) (v:D3Transverse) :
    flat n ρ v=‖v‖^(4*n)*exp (-(2*ρ^2)*‖v‖^2) := by
  rw [flat,saturated,Complex.ofReal_re];field_simp
def test (G:FiveSphere→ℝ) (F:ℝ→ℝ) (v:D3Transverse) :=
  if h:v∈({0}ᶜ:Set D3Transverse) then G ((homeomorphUnitSphereProd D3Transverse) ⟨v,h⟩).1*F ‖v‖ else 0
def cartesian (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (F:ℝ→ℝ) :=
  ∫v:D3Transverse,test G F v*flat n ρ v
theorem polar (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (F:ℝ→ℝ) :
    cartesian n ρ G F=(∫s:FiveSphere,G s ∂sphereMeasure)*(∫r in Ioi (0:ℝ),F r*w n ρ r) := by
  let e:=homeomorphUnitSphereProd D3Transverse
  let R (p:Ioi (0:ℝ)):=F p.val*(p.val^(4*n)*exp (-(2*ρ^2)*p.val^2))
  have H (p:FiveSphere×Ioi (0:ℝ)) : test G F (e.symm p).val *flat n ρ (e.symm p).val=G p.1*R p.2 := by
    rw [test,dif_pos (e.symm p).property,positive_weight]
    change G (e (e.symm p)).1*F ‖(e.symm p).val‖*_ = _
    rw [e.apply_symm_apply];dsimp only [e,R];rw [homeomorphUnitSphereProd_symm_apply_coe,norm_smul,
      Real.norm_eq_abs,abs_of_pos p.2.property,mem_sphere_zero_iff_norm.mp p.1.property,mul_one];ring
  have J : (∫r:Ioi (0:ℝ),R r ∂Measure.volumeIoiPow 5)=(∫r in Ioi (0:ℝ),F r*w n ρ r) := by
    rw [Measure.volumeIoiPow];simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi
      (fun r:ℝ ↦Real.toNNReal (r^5) •(F r*(r^(4*n)*exp (-(2*ρ^2)*r^2))))]
    swap;exact (measurable_subtypeVal.pow_const _).real_toNNReal
    apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
    dsimp only;rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul,w,pow_add];ring
  let v (x:D3Transverse):=test G F x*flat n ρ x
  calc cartesian n ρ G F = ∫u:({0}ᶜ:Set D3Transverse),v u.val ∂volume.comap Subtype.val := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl v,restrict_compl_singleton];rfl
       _ = ∫p:FiveSphere×Ioi (0:ℝ),v (e.symm p).val ∂sphereMeasure.prod (Measure.volumeIoiPow 5) := by
          have P:=(volume:Measure D3Transverse).measurePreserving_homeomorphUnitSphereProd.integral_comp
            e.measurableEmbedding (fun p ↦v (e.symm p).val)
          simpa only [e,Homeomorph.symm_apply_apply,show Module.finrank ℝ D3Transverse=6 by simp [D3Transverse],
            show 6-1=5 by decide,sphereMeasure] using P
       _ = _ := by change (∫p:FiveSphere×Ioi (0:ℝ),test G F (e.symm p).val*flat n ρ (e.symm p).val ∂_) = _
                   simp_rw [H];rw [integral_prod_mul G R,J]
theorem factorized {ρ:ℝ} (h:0<ρ) (n:ℕ) (G:FiveSphere→ℝ):
    ρ^(4*n+1)*cartesian n ρ G (fun _ ↦1)=
       ((2*n+2).factorial/(2^(2*n+4)*ρ^5):ℝ)*(∫s:FiveSphere,G s ∂sphereMeasure) := by
  rw [polar];have E:=density_size h n
  simp only [moment,Nat.mul_zero,pow_zero,one_mul] at E
  simpa only [one_mul,mul_left_comm,mul_comm,mul_assoc] using congrArg (fun t:ℝ ↦t*∫s:FiveSphere,G s ∂sphereMeasure) E
theorem angular_exact {ρ:ℝ} (h:0<ρ) (n:ℕ) (G:FiveSphere→ℝ) :
    cartesian n ρ G (fun _ ↦1)/cartesian n ρ (fun _ ↦1) (fun _ ↦1)=(∫s:FiveSphere,G s ∂sphereMeasure)/π^3 := by
  have P:=pos h n 0;simp only [moment,Nat.mul_zero,pow_zero,one_mul] at P
  simp only [polar,one_mul,integral_const,smul_eq_mul,mul_one,fiveSphere_area]
  field_simp [P.ne',pi_ne_zero]
#print axioms polar
#print axioms factorized
#print axioms angular_exact
end AdS5CFT4.Localization.InstantonChiSphere

