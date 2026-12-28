import AdS5CFT4.Protected.ProcaSourceMass

/-! Literal four-dimensional unit-source moment of the gravitino
inversion profile. The coframe slash supplies a radial Γ0 and an
odd tangential numerator. The latter has vanishing mass by a true
measure-preserving antipodal map, not a formal angular average. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5.Source
open AdS5CFT4.Protected.Witten MeasureTheory Real Finset
open scoped BigOperators
def even (i j:Fin 4)(u:E4):ℝ:=
  MaxwellSource.eta i j*MaxwellSource.scalar 4 u-2*ProcaSource.moment 4 i j u
def odd (a i j:Fin 4)(u:E4):ℝ:=u a*even i j u
def normalizer:ℝ:=8/π^2
lemma even_L1(i j:Fin 4):Integrable (even i j):=
  ((MaxwellSource.scalarL1 4 (by norm_num)).const_mul _).sub ((ProcaSource.momentL1 (k:=4) (by norm_num) i j).const_mul _)
theorem even_mass(i j:Fin 4):(∫u:E4,normalizer*even i j u)=MaxwellSource.eta i j:=by
  rw [show normalizer=ProcaSource.normC 4 by norm_num [normalizer,ProcaSource.normC]]
  change (∫u:E4,ProcaSource.profile 4 i j u)=_
  exact ProcaSource.tensor_source_mass (by norm_num) i j
private lemma coord_bound(u:E4)(a:Fin 4):|u a|≤1+‖u‖^2:=by
  have H:|u a|≤‖u‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u a
  nlinarith only [H,sq_nonneg (‖u‖-1/2)]
private lemma odd_one_L1(a:Fin 4):Integrable (fun u:E4=>u a*MaxwellSource.scalar 4 u):=by
  apply (MaxwellSource.scalarL1 3 (by norm_num)).mono' (by apply Measurable.aestronglyMeasurable;unfold MaxwellSource.scalar;fun_prop)
  filter_upwards with u
  have H:0<1+‖u‖^2:=by positivity
  unfold MaxwellSource.scalar
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤((1+‖u‖^2)^4)⁻¹)]
  calc _≤(1+‖u‖^2)*((1+‖u‖^2)^4)⁻¹:=mul_le_mul_of_nonneg_right (coord_bound u a) (by positivity)
       _=_:=by field_simp [H.ne'] <;>ring
private lemma odd_three_L1(a i j:Fin 4):Integrable (fun u:E4=>u a*ProcaSource.moment 4 i j u):=by
  apply (MaxwellSource.scalarL1 3 (by norm_num)).mono' (by apply Measurable.aestronglyMeasurable;unfold ProcaSource.moment MaxwellSource.scalar;fun_prop)
  filter_upwards with u
  have H:0<1+‖u‖^2:=by positivity
  have R:|u i| * |u j|≤1+‖u‖^2:=by
    have A:|u i|≤‖u‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
    have B:|u j|≤‖u‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j
    have K:=mul_le_mul A B (abs_nonneg _) (norm_nonneg _)
    nlinarith only [K]
  unfold ProcaSource.moment MaxwellSource.scalar
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤((1+‖u‖^2)^5)⁻¹)]
  have E:=mul_le_mul (coord_bound u a) R (by positivity : 0≤|u i| * |u j|) (by positivity : 0≤1+‖u‖^2)
  calc _=(|u a| * (|u i| * |u j|))*((1+‖u‖^2)^5)⁻¹:=by ring
       _≤(1+‖u‖^2)^2*((1+‖u‖^2)^5)⁻¹:=mul_le_mul_of_nonneg_right (by simpa [pow_two] using E) (by positivity)
       _=_:=by field_simp [H.ne'] <;>ring
lemma odd_L1(a i j:Fin 4):Integrable (odd a i j):=by
  have E(u:E4):odd a i j u=MaxwellSource.eta i j*(u a*MaxwellSource.scalar 4 u)-
      2*(u a*ProcaSource.moment 4 i j u):=by unfold odd even;ring
  change Integrable (fun u:E4=>odd a i j u)
  simp_rw [E];exact ((odd_one_L1 a).const_mul _).sub ((odd_three_L1 a i j).const_mul _)
lemma antipodal_odd(a i j:Fin 4)(u:E4):odd a i j (-u)= -odd a i j u:=by
  unfold odd even ProcaSource.moment MaxwellSource.scalar
  simp only [PiLp.neg_apply,norm_neg];ring
theorem odd_mass(a i j:Fin 4):(∫u:E4,odd a i j u)=0:=by
  let J:E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.neg ℝ
  have H:=J.measurePreserving.integral_comp J.toHomeomorph.measurableEmbedding (odd a i j)
  change (∫u:E4,odd a i j (-u))=∫u:E4,odd a i j u at H
  simp_rw [antipodal_odd,integral_neg] at H;linarith
#print axioms even_mass
#print axioms odd_L1
#print axioms odd_mass
end AdS5CFT4.Protected.RS5.Source
