import AdS5CFT4.Perturbative.OctagonFermiMoments
/-! Whole-half-line logistic shifts, finite cutoff translations
and a uniform exponentially small reflected tail. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set MeasureTheory Filter
open scoped Topology Interval

def shiftedMom(k:ℕ)(h x:ℝ):ℝ:=x^k*logistic (x-h)
def shiftedInt(k:ℕ)(h:ℝ):ℝ:=∫x in Ioi 0,shiftedMom k h x

theorem shiftedMom_cont(k:ℕ)(h:ℝ):Continuous (shiftedMom k h):=
  (continuous_id.pow k).mul (logistic_cont.comp (continuous_id.sub continuous_const))

theorem shiftedMom_L1(k:ℕ)(h:ℝ):IntegrableOn (shiftedMom k h) (Ioi 0):=by
  apply ((expMoment_L1 k).const_mul (exp h)).mono' (shiftedMom_cont k h).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  have P:0<x:=X
  unfold shiftedMom
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg P.le _) (logistic_pos _).le)]
  calc
    _≤x^k*exp (-(x-h)):=mul_le_mul_of_nonneg_left (logistic_bound _) (pow_nonneg P.le _)
    _=exp h*(x^k*exp (-x)):=by rw [show -(x-h)=h+(-x) by ring,exp_add];ring

theorem shiftedInt_nonneg(k:ℕ)(h:ℝ):0≤shiftedInt k h:=by
  apply setIntegral_nonneg measurableSet_Ioi
  intro x X
  exact mul_nonneg (pow_nonneg (show 0<x from X).le _) (logistic_pos _).le

theorem shiftedInt_bound(k:ℕ)(h:ℝ):shiftedInt k h≤exp h*(k.factorial:ℝ):=by
  rw [←expMoment k,←integral_const_mul]
  unfold shiftedInt
  apply setIntegral_mono_on (shiftedMom_L1 k h) ((expMoment_L1 k).const_mul _) measurableSet_Ioi
  intro x X
  have P:0<x:=X
  unfold shiftedMom
  calc
    _≤x^k*exp (-(x-h)):=mul_le_mul_of_nonneg_left (logistic_bound _) (pow_nonneg P.le _)
    _=exp h*(x^k*exp (-x)):=by rw [show -(x-h)=h+(-x) by ring,exp_add];ring

theorem translation_image(a h:ℝ):(fun x:ℝ=>x+h) '' Ioi a=Ioi (a+h):=by
  ext y;constructor
  · rintro ⟨x,X,rfl⟩; exact add_lt_add_left (show a<x from X) h
  · intro Y
    have T:a+h<y:=Y
    refine ⟨y-h,?_,by ring⟩
    exact (lt_sub_iff_add_lt.mpr T)

theorem translation_jet(x h:ℝ):HasDerivAt (fun y:ℝ=>y+h) 1 x:=by
  simpa using (hasDerivAt_id x).add_const h

theorem translation_Ioi(f:ℝ→ℝ)(a h:ℝ):
    (∫x in Ioi (a+h),f x)=∫x in Ioi a,f (x+h):=by
  have Q:InjOn (fun x:ℝ=>x+h) (Ioi a):=fun x _ y _ E=>by linarith
  have H:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _=>(translation_jet x h).hasDerivWithinAt) Q f
  rw [translation_image] at H
  simpa only [abs_one,one_smul] using H

theorem translation_Ioi_L1(f:ℝ→ℝ)(a h:ℝ):
    IntegrableOn f (Ioi (a+h)) ↔ IntegrableOn (fun x=>f (x+h)) (Ioi a):=by
  have Q:InjOn (fun x:ℝ=>x+h) (Ioi a):=fun x _ y _ E=>by linarith
  have H:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _=>(translation_jet x h).hasDerivWithinAt) Q f
  rw [translation_image] at H
  simpa only [abs_one,one_smul] using H

theorem split_halfline(f:ℝ→ℝ)(h:ℝ)(H:0≤h)(F:IntegrableOn f (Ioi 0)):
    (∫x in Ioi 0,f x)=(∫x in 0..h,f x)+(∫x in Ioi h,f x):=by
  rw [intervalIntegral.integral_of_le H,←setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (F.mono_set (fun x X=>X.1)) (F.mono_set (Ioi_subset_Ioi H)),Ioc_union_Ioi_eq_Ioi H]

#print axioms shiftedInt_bound
#print axioms translation_Ioi
end AdS5CFT4.Perturbative.Octagon
