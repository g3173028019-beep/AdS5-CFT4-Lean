import AdS5CFT4.Protected.GlobalExcitedModeNorm
/-! True four Cartesian vector harmonics on the same round unit
quaternion S3 as the original global metric volume. Their pair
Gram follows from the actual polar disintegration and ambient
orthogonal symmetries of Lebesgue measure. The singlet sum of
squared vector harmonics is pointwise constant. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real MeasureTheory Finset Set
open AdS5CFT4.Moduli.Global (QSpace S3 area3 unit3_area)
open scoped Classical Topology Quaternion
local instance:MeasurableSpace QSpace:=borel _
local instance:BorelSpace QSpace:=⟨rfl⟩
local instance:IsFiniteMeasure area3:=inferInstanceAs (IsFiniteMeasure ((volume:Measure QSpace).toSphere))

abbrev E4:=EuclideanSpace ℝ (Fin 4)
def qc(x:QSpace)(i:Fin 4):ℝ:=Quaternion.linearIsometryEquivTuple x i
def coords(s:S3)(i:Fin 4):ℝ:=qc s.val i

lemma qc_norm(x:QSpace):∑i:Fin 4,qc x i^2=‖x‖^2:=by
 have H:=PiLp.norm_sq_eq_of_L2 (fun _:Fin 4=>ℝ) (Quaternion.linearIsometryEquivTuple x)
 simp only [LinearIsometryEquiv.norm_map,Real.norm_eq_abs,sq_abs] at H
 exact H.symm

lemma sphere_coords(s:S3):∑i:Fin 4,coords s i^2=1:=by
 rw [show (∑i:Fin 4,coords s i^2)=∑i:Fin 4,qc s.val i^2 by rfl,qc_norm,
   mem_sphere_zero_iff_norm.mp s.property,one_pow]

lemma real_radial_mass:
 (∫r:Ioi (0:ℝ),r.val^2*exp (-r.val^2) ∂Measure.volumeIoiPow 3)=1:=by
 have H:=integral_rpow_mul_exp_neg_rpow (p:=2) (q:=5) (by norm_num) (by norm_num)
 norm_num [Real.Gamma_nat_eq_factorial] at H
 rw [Measure.volumeIoiPow]
 simp only [ENNReal.ofReal]
 rw [integral_withDensity_eq_integral_smul,integral_subtype_comap (measurableSet_Ioi (a:=(0:ℝ))) (fun r:ℝ=>Real.toNNReal (r^3) • (r^2*exp (-r^2)))]
 · rw [←H]
   apply setIntegral_congr_fun measurableSet_Ioi
   intro r hr
   dsimp only
   rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
   ring
 · exact (measurable_subtypeVal.pow_const _).real_toNNReal

def flatMoment(i j:Fin 4):ℝ:=∫x:QSpace,qc x i*qc x j*exp (-‖x‖^2)

theorem actual_polar_moment(i j:Fin 4):
 flatMoment i j=∫s:S3,coords s i*coords s j ∂area3:=by
 let e:=homeomorphUnitSphereProd QSpace
 have E(p:S3×Ioi (0:ℝ)):
  qc (e.symm p).val i*qc (e.symm p).val j*exp (-‖(e.symm p).val‖^2)=
  (coords p.1 i*coords p.1 j)*(p.2.val^2*exp (-p.2.val^2)):=by
   change qc ((homeomorphUnitSphereProd QSpace).symm p).val i*
    qc ((homeomorphUnitSphereProd QSpace).symm p).val j*exp (-‖((homeomorphUnitSphereProd QSpace).symm p).val‖^2)=_
   rw [homeomorphUnitSphereProd_symm_apply_coe,norm_smul,Real.norm_eq_abs,
     abs_of_nonneg p.2.property.le,mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
   unfold coords qc
   simp only [map_smul,PiLp.smul_apply,smul_eq_mul]
   ring
 unfold flatMoment
 calc _=∫x:({0}ᶜ:Set QSpace),qc x.val i*qc x.val j*exp (-‖x.val‖^2) ∂volume.comap Subtype.val:=by
       rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x:QSpace=>qc x i*qc x j*exp (-‖x‖^2)),restrict_compl_singleton]
      _=∫p,qc (e.symm p).val i*qc (e.symm p).val j*exp (-‖(e.symm p).val‖^2) ∂area3.prod (Measure.volumeIoiPow 3):=by
        have H:=(volume:Measure QSpace).measurePreserving_homeomorphUnitSphereProd.integral_comp
         e.measurableEmbedding (fun p=>qc (e.symm p).val i*qc (e.symm p).val j*exp (-‖(e.symm p).val‖^2))
        simpa only [e,Homeomorph.symm_apply_apply,Quaternion.finrank_eq_four,show 4-1=3 by decide,area3] using H
      _=_:=by simp_rw [E];rw [integral_prod_mul (fun s:S3=>coords s i*coords s j) (fun r:Ioi (0:ℝ)=>r.val^2*exp (-r.val^2)),real_radial_mass,mul_one]

private def flip(i:Fin 4):QSpace≃ₗᵢ[ℝ]QSpace:=
 (Quaternion.linearIsometryEquivTuple.trans (LinearIsometryEquiv.piLpCongrRight 2
   (fun j=>if j=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ))).trans
 Quaternion.linearIsometryEquivTuple.symm

private lemma flip_read(i j:Fin 4)(x:QSpace):
 qc (flip i x) j=if j=i then -qc x j else qc x j:=by
 simp only [qc,flip,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.piLpCongrRight_apply,PiLp.toLp_apply]
 split_ifs <;> rfl

lemma offdiag_zero(i j:Fin 4)(h:i≠j):flatMoment i j=0:=by
 have J:=(flip i).measurePreserving.integral_comp (flip i).toHomeomorph.measurableEmbedding
  (fun x=>qc x i*qc x j*exp (-‖x‖^2))
 simp only [flip_read,ite_true,if_neg h.symm,(flip i).norm_map,neg_mul] at J
 rw [integral_neg] at J
 unfold flatMoment
 linarith

private def swapQ(i j:Fin 4):QSpace≃ₗᵢ[ℝ]QSpace:=
 (Quaternion.linearIsometryEquivTuple.trans
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j))).trans Quaternion.linearIsometryEquivTuple.symm

private lemma swap_read(i j:Fin 4)(x:QSpace):qc (swapQ i j x) i=qc x j:=by
 simp only [qc,swapQ,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.piLpCongrLeft_apply]
 change Quaternion.linearIsometryEquivTuple x ((Equiv.swap i j).symm i)=_
 simp

lemma diag_equal(i j:Fin 4):flatMoment i i=flatMoment j j:=by
 have J:=(swapQ i j).measurePreserving.integral_comp (swapQ i j).toHomeomorph.measurableEmbedding
  (fun x=>qc x i*qc x i*exp (-‖x‖^2))
 simp_rw [swap_read,(swapQ i j).norm_map] at J
 exact J.symm

lemma coord_product_integrable(i j:Fin 4):Integrable (fun s:S3=>coords s i*coords s j) area3:=by
 letI:CompactSpace S3:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:QSpace) 1)
 have H:Continuous (fun s:S3=>coords s i*coords s j):=by
   unfold coords qc
   exact ((PiLp.continuous_apply 2 _ i).comp (Quaternion.linearIsometryEquivTuple.continuous.comp continuous_subtype_val)).mul
     ((PiLp.continuous_apply 2 _ j).comp (Quaternion.linearIsometryEquivTuple.continuous.comp continuous_subtype_val))
 exact H.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem actual_angular_pair(i j:Fin 4):
 (∫s:S3,coords s i*coords s j ∂area3)=if i=j then π^2/2 else 0:=by
 rw [←actual_polar_moment]
 by_cases h:i=j
 · subst j
   rw [if_pos rfl]
   have J:(∑k:Fin 4,flatMoment k k)=area3.real univ:=by
     simp_rw [actual_polar_moment]
     rw [←integral_finsetSum _ (fun k _=>coord_product_integrable k k)]
     have E(s:S3):(∑k:Fin 4,coords s k*coords s k)=1:=by simpa only [pow_two] using sphere_coords s
     simp_rw [E]
     simp
   simp_rw [diag_equal _ i,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,unit3_area] at J
   norm_num at J
   linarith
 · rw [if_neg h,offdiag_zero i j h]

def vectorHarmonic(s:S3)(i:Fin 4):ℝ:=2*coords s i/sqrt (2*π^2)

theorem vector_gram(i j:Fin 4):
 (∫s:S3,vectorHarmonic s i*vectorHarmonic s j ∂area3)=if i=j then 1 else 0:=by
 unfold vectorHarmonic
 have E(s:S3):2*coords s i/sqrt (2*π^2)*(2*coords s j/sqrt (2*π^2))=
 (4/(2*π^2))*(coords s i*coords s j):=by
  field_simp [show sqrt (2*π^2)≠0 by positivity,pi_ne_zero]
  rw [sq_sqrt (by positivity)]
  ring
 simp_rw [E]
 rw [integral_const_mul,actual_angular_pair]
 split_ifs <;>field_simp [pi_ne_zero] <;> ring

theorem vector_singlet(s:S3):∑i:Fin 4,(vectorHarmonic s i)^2=4/(2*π^2):=by
 have E(i:Fin 4):(vectorHarmonic s i)^2=4/(2*π^2)*(coords s i)^2:=by
   unfold vectorHarmonic
   rw [div_pow,mul_pow,sq_sqrt (by positivity)]
   ring
 simp_rw [E]
 rw [←mul_sum,sphere_coords,mul_one]

#print axioms actual_angular_pair
#print axioms vector_gram
#print axioms vector_singlet
end AdS5CFT4.Protected.GlobalQuartic.Excited
