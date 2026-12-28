import AdS5CFT4.Protected.RoundFiveMoments
/-! Actual round physical cylinder S³ angular measure in four real
Cartesian directions (two complex planes). The ordinary Lebesgue
polar disintegration has real radial weight r³. This is a new
four-dimensional measure; the checked one-plane Gaussian kernel
is reused, not the six-dimensional angular normalization. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open MeasureTheory Set BigOperators
open scoped ComplexConjugate
abbrev T:=EuclideanSpace ℂ (Fin 2)
abbrev S:=Metric.sphere (0:T) 1
def angular : Measure S := (volume:Measure T).toSphere
instance : IsFiniteMeasure angular:=inferInstanceAs (IsFiniteMeasure ((volume:Measure T).toSphere))
def coords:(Fin 2→ℂ)≃L[ℝ]T:=(PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℂ)).symm
theorem dimension:Module.finrank ℝ T=4:=by rw [finrank_real_of_complex T];simp [T]

private theorem coordinate_mass:
    (∫v:Fin 2→ℂ,Real.exp (-(‖coords v‖^2)))=Real.pi^2:=by
  have sep(v:Fin 2→ℂ):Real.exp (-(‖coords v‖^2))=∏i,Real.exp (-(‖v i‖^2)):=by
    change Real.exp (-(‖WithLp.toLp 2 v‖^2))=_
    rw [PiLp.norm_sq_eq_of_L2,←Finset.sum_neg_distrib,Real.exp_sum]
  simp_rw [sep]
  rw [integral_fintype_prod_volume_eq_prod (fun (_:Fin 2) (z:ℂ)=>Real.exp (-(‖z‖^2)))]
  have h:=AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial_integral 0
  simp [AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial] at h
  simp [h]

theorem coords_preserving:MeasurePreserving coords:=by
  let μ:=Measure.map coords (volume:Measure (Fin 2→ℂ))
  let ν:=(volume:Measure T)
  let c:=Measure.addHaarScalarFactor μ ν
  have hμ:μ=c • ν:=Measure.isAddLeftInvariant_eq_smul μ ν
  have hfun(f:T→ℝ):(∫x:Fin 2→ℂ,f (coords x))=(c:ℝ)*(∫x:T,f x):=by
    calc
      _=∫x,f x ∂μ:=(integral_map_equiv coords.toHomeomorph.toMeasurableEquiv f).symm
      _=_:=by rw [hμ,integral_smul_nnreal_measure];rfl
  have h:=hfun (fun x=>Real.exp (-(‖x‖^2)))
  have hz:=GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=T) (b:=1) zero_lt_one
  rw [dimension] at hz
  norm_num at hz
  rw [coordinate_mass,hz] at h
  have one:(c:ℝ)=1:=by nlinarith [pow_pos Real.pi_pos 2]
  have one':c=1:=NNReal.coe_injective (by simpa using one)
  exact ⟨coords.continuous.measurable,by change μ=ν;rw [hμ,one',one_smul]⟩

def raw (x:T):ℂ:=Real.exp (-(‖x‖^2))

theorem radial_weight(n:ℕ):
    (∫r:Ioi (0:ℝ),r.val^(2*n)*Real.exp (-(r.val^2)) ∂Measure.volumeIoiPow 3)=
      ((n+1).factorial:ℝ)/2:=by
  have gaussian_radial(m:ℕ):
      (∫r in Ioi (0:ℝ),r^(2*m+1)*Real.exp (-(r^2)))=(m.factorial:ℝ)/2:=by
    have h:=integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((2*m+1:ℕ):ℝ))
      (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    simp only [Real.rpow_natCast,Real.rpow_two] at h
    rw [show (((2*m+1:ℕ):ℝ)+1)/2=(m:ℝ)+1 by push_cast;ring,Real.Gamma_nat_eq_factorial] at h
    simpa [Real.rpow_natCast,Real.rpow_two,div_eq_mul_inv,mul_comm] using h
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi
    (fun a:ℝ=>Real.toNNReal (a^3) • (a^(2*n)*Real.exp (-(a^2))))]
  rotate_left
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal
  rw [←gaussian_radial (n+1)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr=>?_
  rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul,←mul_assoc,←pow_add]
  congr 2;omega

theorem polar_split {n:ℕ}(F:T→ℂ)
    (hf:∀r:ℝ,0<r→∀x:T,F (r • x)=(r:ℂ)^(2*n)*F x):
    (∫x:T,F x*raw x)=(∫s:S,F s.val ∂angular)*((n+1).factorial:ℂ)/2:=by
  let e:=homeomorphUnitSphereProd T
  have hp(p:S×Ioi (0:ℝ)):F (e.symm p).val*raw (e.symm p).val=
      F p.1.val*((p.2.val^(2*n)*Real.exp (-(p.2.val^2)):ℝ):ℂ):=by
    change F ((homeomorphUnitSphereProd T).symm p).val*raw ((homeomorphUnitSphereProd T).symm p).val=_
    rw [homeomorphUnitSphereProd_symm_apply_coe,hf _ p.2.property,raw,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg p.2.property.le,mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
    push_cast;ring
  calc
    _=∫x:({0}ᶜ:Set T),F x.val*raw x.val ∂volume.comap Subtype.val:=by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x=>F x*raw x),restrict_compl_singleton]
    _=∫p,F (e.symm p).val*raw (e.symm p).val ∂angular.prod (Measure.volumeIoiPow 3):=by
      have h:=(volume:Measure T).measurePreserving_homeomorphUnitSphereProd.integral_comp
        e.measurableEmbedding (fun p=>F (e.symm p).val*raw (e.symm p).val)
      simpa only [e,Homeomorph.symm_apply_apply,dimension,show 4-1=3 from rfl,angular] using h
    _=_:=by
      simp_rw [hp]
      rw [integral_prod_mul (fun s:S=>F s.val) (fun r:Ioi (0:ℝ)=>((r.val^(2*n)*Real.exp (-(r.val^2)):ℝ):ℂ)),
          integral_complex_ofReal,radial_weight]
      push_cast;ring

#print axioms coords_preserving
#print axioms polar_split
end AdS5CFT4.SUSY.SpinningMarginal
