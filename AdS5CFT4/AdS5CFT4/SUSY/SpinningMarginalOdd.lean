import AdS5CFT4.SUSY.SpinningMarginalUnequalEven
/-! Odd degree also has literally zero angular integral: the underlying
four-dimensional Gaussian is invariant under antipodal reflection.
The general positive radial Gamma weight ensures the vanishing is a
property of the ordinary S³ measure, not a parity postulate. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open MeasureTheory Set BigOperators Complex

theorem radial_total(m:ℕ):
    (∫r:Ioi (0:ℝ),r.val^m*Real.exp (-(r.val^2)) ∂Measure.volumeIoiPow 3)=
      Real.Gamma (((m:ℝ)+4)/2)/2:=by
  have H:=_root_.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((m+3:ℕ):ℝ))
    (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast,Real.rpow_two] at H
  rw [show (((m+3:ℕ):ℝ)+1)/2=((m:ℝ)+4)/2 by push_cast;ring] at H
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi
    (fun a:ℝ=>Real.toNNReal (a^3) • (a^m*Real.exp (-(a^2))))]
  rotate_left
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal
  rw [show Real.Gamma (((m:ℝ)+4)/2)/2=∫r in Ioi (0:ℝ),r^(m+3)*Real.exp (-(r^2)) by
    simpa [Real.rpow_natCast,Real.rpow_two,div_eq_mul_inv,mul_comm] using H.symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr=>?_
  rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul,←mul_assoc,←pow_add]
  congr 2;omega

theorem polar_split_total(m:ℕ)(F:T→ℂ)
    (hf:∀r:ℝ,0<r→∀x:T,F (r • x)=(r:ℂ)^m*F x):
    (∫x:T,F x*raw x)=(∫s:S,F s.val ∂angular)*(Real.Gamma (((m:ℝ)+4)/2)/2:ℝ):=by
  let e:=homeomorphUnitSphereProd T
  have hp(p:S×Ioi (0:ℝ)):F (e.symm p).val*raw (e.symm p).val=
      F p.1.val*((p.2.val^m*Real.exp (-(p.2.val^2)):ℝ):ℂ):=by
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
      rw [integral_prod_mul (fun s:S=>F s.val) (fun r:Ioi (0:ℝ)=>((r.val^m*Real.exp (-(r.val^2)):ℝ):ℂ)),
          integral_complex_ofReal,radial_total]

theorem actual_odd_pair(z w:Four)(p q:ℕ)(O:Odd (p+q)):
    (∫s:S,pol z s.val^p*pol w s.val^q ∂angular)=0:=by
  let F:=fun x:T=>pol z x^p*pol w x^q
  have H:=polar_split_total (p+q) F (fun r hr x=>by
    unfold F
    rw [pol_hom,pol_hom,mul_pow,mul_pow,pow_add];ring)
  have E(x:T):F (-x)*raw (-x)=-(F x*raw x):=by
    unfold F raw
    have Z:pol z (-x)= -pol z x:=by simpa using pol_hom z (-1) x
    have W:pol w (-x)= -pol w x:=by simpa using pol_hom w (-1) x
    rw [Z,W,norm_neg,show -pol z x=(-1:ℂ)*pol z x by ring,
      show -pol w x=(-1:ℂ)*pol w x by ring,mul_pow,mul_pow]
    have P:(-1:ℂ)^p*(-1:ℂ)^q=(-1:ℂ):=by rw [←pow_add,O.neg_one_pow]
    calc
      _=((-1:ℂ)^p*(-1:ℂ)^q)*(pol z x^p*pol w x^q*(Real.exp (-(‖x‖^2)):ℂ)):=by ring
      _=_:=by rw [P];ring
  have R:= (Measure.measurePreserving_neg (volume:Measure T)).integral_comp
    (MeasurableEquiv.neg T).measurableEmbedding (fun x=>F x*raw x)
  change (∫x:T,F (-x)*raw (-x))=(∫x:T,F x*raw x) at R
  simp_rw [E,integral_neg] at R
  have Z:(∫x:T,F x*raw x)=0:=by linear_combination -R/2
  rw [Z] at H
  have G:(Real.Gamma ((((p+q:ℕ):ℝ)+4)/2)/2:ℝ)≠0:=
    (div_pos (Real.Gamma_pos_of_pos (by positivity)) (by norm_num)).ne'
  have G':((Real.Gamma ((((p+q:ℕ):ℝ)+4)/2)/2:ℝ):ℂ)≠0:=by exact_mod_cast G
  exact (mul_eq_zero.mp H.symm).resolve_right G'

#print axioms polar_split_total
#print axioms actual_odd_pair
end AdS5CFT4.SUSY.SpinningMarginal
