import AdS5CFT4.Gauge.BulkSoundGreen

/-! # Bounded right-hand Volterra moment with inverse radial weight
The EF Maxwell/RN normal form needs x/y, not shear gravity's (x/y)³.
The construction handles arbitrary nonnegative integral power, including
the apparent 0/0 at one endpoint of zero integration measure. -/
noncomputable section
namespace AdS5CFT4.Gauge.RadialRatio
open BulkSound ShearVolterra Set Filter MeasureTheory
open scoped Topology
def kernel (n:ℕ) (X:S) (x:Seg) (t:ℝ):=(((x:ℝ)/y x t:ℝ):ℂ)^n*X (sample x t)
private theorem bt (x:Seg) (t:ℝ):0≤(x:ℝ)/y x t ∧ (x:ℝ)/y x t≤1:=by
  have p:=x.property.1.trans (ybound x t)
  refine ⟨div_nonneg x.property.1 p,?_⟩
  by_cases h:y x t=0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne p (Ne.symm h))).mpr (ybound x t)
private theorem st (x:Seg):Continuous (sample x):=by apply Continuous.subtype_mk;unfold y;exact continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp clipC))
private theorem sx (t:ℝ):Continuous (fun x=>sample x t):=by apply Continuous.subtype_mk;unfold y;fun_prop
private theorem bound (n:ℕ) (X:S) (x:Seg) (t:ℝ):‖kernel n X x t‖≤‖X‖:=by
  unfold kernel;rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bt x t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (bt x t).1 (bt x t).2) |>.trans (X.norm_coe_le_norm _)
private theorem meas (n:ℕ) (X:S) (x:Seg):Measurable (kernel n X x):=by
  have Y:Continuous (y x):=continuous_subtypeVal.comp (st x)
  unfold kernel;exact ((Complex.continuous_ofReal.measurable.comp (measurable_const.div Y.measurable)).pow_const n).mul (X.continuous.comp (st x)).measurable
private theorem int (n:ℕ) (X:S) (x:Seg):IntervalIntegrable (kernel n X x) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_const (by simp)).mono' (meas n X x).aestronglyMeasurable (.of_forall (bound n X x))
def value (n:ℕ) (X:S):S where
  toFun x:= ∫t in (0:ℝ)..1,kernel n X x t
  continuous_toFun:=by
    apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _=>‖X‖)
      (fun x=>(meas n X x).aestronglyMeasurable) (fun x=>.of_forall (fun t _=>bound n X x t)) intervalIntegrable_const
    apply Filter.Eventually.of_forall;intro t ht;rw [uIoc_of_le zero_le_one] at ht
    have hp:0<(clip t:ℝ):=by rw [clip,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)];exact ht.1
    have yy (x:Seg):0<y x t:=by
      by_cases z:(x:ℝ)=0
      · simpa [y,z] using hp
      · exact (lt_of_le_of_ne x.property.1 (Ne.symm z)).trans_le (ybound x t)
    have ys:Continuous (fun x=>y x t):=continuous_subtypeVal.comp (sx t)
    exact ((Complex.continuous_ofReal.comp (continuous_subtypeVal.div ys (fun x=>(yy x).ne'))).pow n).mul (X.continuous.comp (sx t))
def op (n:ℕ):EndS:=LinearMap.mkContinuous
  { toFun:=value n
    map_add':=by
      intro X Y;ext x
      change (∫t in (0:ℝ)..1,kernel n (X+Y) x t)=(∫t in (0:ℝ)..1,kernel n X x t)+(∫t in (0:ℝ)..1,kernel n Y x t)
      rw [←intervalIntegral.integral_add (int n X x) (int n Y x)]
      apply intervalIntegral.integral_congr;intro t _;simp [kernel,mul_add]
    map_smul':=by
      intro c X;ext x;change (∫t in (0:ℝ)..1,kernel n (c•X) x t)=c*(∫t in (0:ℝ)..1,kernel n X x t)
      rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro t _;simp [kernel];ring }
  1 (by
    intro X;rw [one_mul];apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr;intro x
    simpa [value] using intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (fun t _=>bound n X x t))

theorem genuine (n:ℕ) (X:S) (x:Seg) (p:0<(x:ℝ)):
    (1-(x:ℝ):ℂ)*op n X x=((x:ℝ):ℂ)^n*(∫t in (x:ℝ)..1,extn X t/(t:ℂ)^n):=by
  let f:=fun t:ℝ=>extn X t/(t:ℂ)^n
  have eq (t:ℝ) (h:t∈uIcc (0:ℝ) 1):kernel n X x t=((x:ℝ):ℂ)^n*f ((x:ℝ)+(1-x)*t):=by
    rw [uIcc_of_le zero_le_one] at h
    have yv:(sample x t:ℝ)=(x:ℝ)+(1-x)*t:=by simp [sample,y,clip,projIcc_of_mem zero_le_one h]
    change (((x:ℝ)/(sample x t:ℝ):ℝ):ℂ)^n*_=_;rw [←yv];unfold f;rw [ext_val];push_cast;ring
  have h:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) f (1-(x:ℝ)) (x:ℝ)
  simp only [mul_zero,add_zero,mul_one,Complex.real_smul] at h
  rw [show (x:ℝ)+(1-(x:ℝ))=1 by ring] at h
  change (1-(x:ℝ):ℂ)*(∫t in (0:ℝ)..1,kernel n X x t)=_
  rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_const_mul,mul_left_comm,←h];push_cast;rfl
#print axioms genuine
end AdS5CFT4.Gauge.RadialRatio
