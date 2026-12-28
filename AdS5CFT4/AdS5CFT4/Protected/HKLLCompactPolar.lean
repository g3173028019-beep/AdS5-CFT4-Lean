import AdS5CFT4.Protected.HKLLFourGaussian
import AdS5CFT4.Protected.ContactParameters
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Actual compact B⁴ radial measure. A common polar
disintegration for every homogeneous Cartesian observable is
proved for genuine Euclidean Lebesgue volume; the bounded-ball
weight (1−r²)^(Δ−4) requires Δ>3. The radial Beta/Gamma ratio
is independent of any bulk field equation. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open MeasureTheory Set Real Complex
open AdS5CFT4.Protected.Witten.Contact
open scoped BigOperators
abbrev S:=Metric.sphere (0:T) 1
def angular:Measure S:=(volume:Measure T).toSphere
instance : IsFiniteMeasure angular:=inferInstanceAs (IsFiniteMeasure ((volume:Measure T).toSphere))
def radialMeasure:Measure (Ioi (0:ℝ)):=Measure.volumeIoiPow 3
instance : SigmaFinite radialMeasure:=inferInstanceAs (SigmaFinite (Measure.volumeIoiPow 3))
def radialI(n:ℕ)(g:ℝ→ℂ):ℂ:=∫r:Ioi (0:ℝ),((r.val:ℂ)^n)*g r.val ∂radialMeasure
lemma polar(n:ℕ)(F:T→ℂ)(g:ℝ→ℂ)(hF:∀ r:ℝ,0<r→∀x:T,F (r • x)=(r:ℂ)^n*F x):
    (∫x:T,F x*g ‖x‖)=(∫s:S,F s.val ∂angular)*radialI n g:=by
  let e:=homeomorphUnitSphereProd T
  have H(p:S×Ioi (0:ℝ)):F (e.symm p).val*g ‖(e.symm p).val‖=
      F p.1.val*((p.2.val:ℂ)^n*g p.2.val):=by
    change F ((homeomorphUnitSphereProd T).symm p).val*g ‖((homeomorphUnitSphereProd T).symm p).val‖=_
    rw [homeomorphUnitSphereProd_symm_apply_coe,hF _ p.2.property,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg p.2.property.le,mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
    ring
  calc _=∫x:({0}ᶜ:Set T),F x.val*g ‖x.val‖ ∂volume.comap Subtype.val:=by
         rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x=>F x*g ‖x‖),restrict_compl_singleton]
       _=∫p,F (e.symm p).val*g ‖(e.symm p).val‖ ∂angular.prod radialMeasure:=by
         have E:=(volume:Measure T).measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding
           (fun p=>F (e.symm p).val*g ‖(e.symm p).val‖)
         simpa only [e,Homeomorph.symm_apply_apply,dim_real,show 4-1=3 from rfl,angular,radialMeasure] using E
       _=_:=by
         simp_rw [H]
         rw [integral_prod_mul (fun s:S=>F s.val) (fun r:Ioi (0:ℝ)=>(r.val:ℂ)^n*g r.val)]
         rfl
lemma radial_real(n:ℕ)(g:ℝ→ℝ):
    radialI n (fun r=>(g r:ℂ))=((∫r:ℝ in Ioi 0,r^(n+3)*g r):ℝ):=by
  unfold radialI radialMeasure Measure.volumeIoiPow
  simp_rw [←Complex.ofReal_pow,←Complex.ofReal_mul]
  simp only [ENNReal.ofReal]
  rw [integral_complex_ofReal,integral_withDensity_eq_integral_smul]
  · congr 1
    rw [integral_subtype_comap measurableSet_Ioi (fun r:ℝ=>Real.toNNReal (r^3) • (r^n*g r))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have h:0<r:=hr
    change Real.toNNReal (r^3) • (r^n*g r)=r^(n+3)*g r
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg h.le _),smul_eq_mul,←mul_assoc,←pow_add]
    congr 2;omega
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal
def gaussianRad(r:ℝ):ℝ:=Real.exp (-(r^2))
def compactRad(d r:ℝ):ℝ:=if r<1 then (1-r^2)^(d-4) else 0
lemma gaussian_radial(n:ℕ):
    radialI n (fun r=>(gaussianRad r:ℂ))=(Real.Gamma (((n:ℝ)+4)/2)/2:ℝ):=by
  rw [radial_real]
  congr 1
  unfold gaussianRad
  have H:=_root_.integral_rpow_mul_exp_neg_rpow (p:=(2:ℝ)) (q:=((n+3:ℕ):ℝ)) (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast,Real.rpow_two] at H
  rw [show (((n+3:ℕ):ℝ)+1)/2=((n:ℝ)+4)/2 by push_cast;ring] at H
  simpa [one_div,div_eq_mul_inv,mul_comm] using H
lemma square_target:(fun r:ℝ=>r^2) '' Ioo 0 1=Ioo 0 1:=by
  ext y;constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨sq_pos_of_pos hr.1,by nlinarith [hr.1,hr.2]⟩
  · intro hy;refine ⟨Real.sqrt y,⟨Real.sqrt_pos.mpr hy.1,?_⟩,Real.sq_sqrt hy.1.le⟩
    have H:=Real.sq_sqrt hy.1.le
    by_contra! E;nlinarith [hy.2]
lemma compact_radial(n:ℕ)(d:ℝ)(hd:3<d):
    radialI n (fun r=>(compactRad d r:ℂ))=
      (beta (((n:ℝ)+4)/2) (d-3)/2:ℝ):=by
  rw [radial_real];congr 1
  have E:(∫r:ℝ in Ioi 0,r^(n+3)*compactRad d r)=∫r:ℝ in Ioo 0 1,r^(n+3)*(1-r^2)^(d-4):=by
    unfold compactRad
    rw [show (fun r:ℝ=>r^(n+3)*(if r<1 then (1-r^2)^(d-4) else 0))=
        (Iio 1).indicator (fun r:ℝ=>r^(n+3)*(1-r^2)^(d-4)) by ext r;by_cases hr:r<1<;>simp [hr]]
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio (1:ℝ) ∩ Ioi 0=Ioo 0 1 from Set.inter_comm _ _]
  rw [E]
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=fun r:ℝ=>r^2)
    measurableSet_Ioo (fun r _=>(hasDerivAt_pow 2 r).hasDerivWithinAt)
    (by intro x hx y hy h;nlinarith [hx.1,hy.1]) (fun y:ℝ=>y^(((n:ℝ)+4)/2-1)*(1-y)^(d-4))
  rw [square_target] at H
  have J:(∫r:ℝ in Ioo 0 1,r^(n+3)*(1-r^2)^(d-4))=
      (1/2:ℝ)*(∫y:ℝ in Ioo 0 1,y^(((n:ℝ)+4)/2-1)*(1-y)^(d-4)):=by
    rw [H,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp only [Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,smul_eq_mul]
    change r^(n+3)*(1-r^2)^(d-4)= (1/2:ℝ)*(|2*r| * ((r^2)^(((n:ℝ)+4)/2-1)*(1-r^2)^(d-4)))
    rw [abs_of_pos (mul_pos (by norm_num) hr.1),←Real.rpow_natCast r 2,←Real.rpow_mul hr.1.le]
    have A:((2:ℕ):ℝ)*(((n:ℝ)+4)/2-1)=((n+2:ℕ):ℝ):=by push_cast;ring
    rw [A,Real.rpow_natCast r (n+2),show r^(n+3)=r^(n+2)*r by rw [←pow_succ]]
    ring
  rw [J,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
  rw [show d-4=(d-3)-1 by ring,beta_integral (show 0<((n:ℝ)+4)/2 by positivity) (sub_pos.mpr hd)]
  unfold beta;ring
def compactMoment(d:ℝ)(n:ℕ)(F:T→ℂ):ℂ:=∫x:T,F x*(compactRad d ‖x‖:ℝ)
theorem compact_gaussian_ratio(d:ℝ)(hd:3<d)(n:ℕ)(F:T→ℂ)
    (hF:∀r:ℝ,0<r→∀x:T,F (r • x)=(r:ℂ)^n*F x):
    compactMoment d n F=(Real.Gamma (d-3)/Real.Gamma ((n:ℝ)/2+d-1):ℝ)*(∫x:T,F x*(gaussianRad ‖x‖:ℝ)):=by
  rw [compactMoment,polar n F (fun r=>(compactRad d r:ℂ)) hF,polar n F (fun r=>(gaussianRad r:ℂ)) hF,gaussian_radial,compact_radial n d hd]
  unfold beta
  push_cast
  have E:((n:ℝ)+4)/2+(d-3)=(n:ℝ)/2+d-1:=by ring
  rw [E]
  ring
#print axioms polar
#print axioms compact_radial
#print axioms compact_gaussian_ratio
end AdS5CFT4.Protected.HKLL
