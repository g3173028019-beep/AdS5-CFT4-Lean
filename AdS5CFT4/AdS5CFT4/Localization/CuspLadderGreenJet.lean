import AdS5CFT4.Localization.CuspLadderBirmanRows
/-! The actual one-dimensional decaying Green convolution:
(−∂²+a²)G=h. Both moving half-space integrals supply genuine FTC
derivatives. For nonnegative h the signed first derivative obeys
|G'|≤aG. This is the actual function and not a symbolic delta
identity for an unproved distributional convolution. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman.Green

def left(a:ℝ)(h:ℝ→ℝ)(x:ℝ):ℝ:=∫y in Iic x,exp (a*y)*h y
def right(a:ℝ)(h:ℝ→ℝ)(x:ℝ):ℝ:=∫y in Ioi x,exp (-a*y)*h y
def value(a:ℝ)(h:ℝ→ℝ)(x:ℝ):ℝ:=(∫y,kernel a x y*h y)/(2*a)
def slope(a:ℝ)(h:ℝ→ℝ)(x:ℝ):ℝ:=(-exp (-a*x)*left a h x+exp (a*x)*right a h x)/2

lemma left_int{a:ℝ}(A:0<a){h:ℝ→ℝ}(I:Integrable h)(x:ℝ):
    IntegrableOn (fun y=>exp (a*y)*h y) (Iic x):=by
  have C:Continuous (fun y:ℝ=>exp (a*y)):=by fun_prop
  apply (I.norm.const_mul (exp (a*x))).integrableOn.mono'
    (C.aestronglyMeasurable.mul I.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y Y
  change ‖exp (a*y)*h y‖≤exp (a*x)*‖h y‖
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left Y A.le)) (norm_nonneg _)

lemma right_int{a:ℝ}(A:0<a){h:ℝ→ℝ}(I:Integrable h)(x:ℝ):
    IntegrableOn (fun y=>exp (-a*y)*h y) (Ioi x):=by
  have C:Continuous (fun y:ℝ=>exp (-a*y)):=by fun_prop
  apply (I.norm.const_mul (exp (-a*x))).integrableOn.mono'
    (C.aestronglyMeasurable.mul I.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y Y
  change ‖exp (-a*y)*h y‖≤exp (-a*x)*‖h y‖
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonpos_left Y.le (by linarith))) (norm_nonneg _)

lemma convolution_integrable(a x:ℝ){h:ℝ→ℝ}(I:Integrable h):Integrable (fun y=>kernel a x y*h y):=by
  apply I.norm.mono' ((kernel_cont a x).aestronglyMeasurable.mul I.aestronglyMeasurable)
  apply ae_of_all
  intro y
  change ‖kernel a x y*h y‖≤‖h y‖
  rw [norm_mul,Real.norm_of_nonneg (kernel_pos a x y).le]
  simpa using mul_le_mul_of_nonneg_right (kernel_le a x y) (norm_nonneg (h y))

lemma kernel_left{a x y:ℝ}(A:0<a)(Y:y≤x):
    kernel a x y=exp (-a*x)*exp (a*y):=by
  unfold kernel
  rw [abs_of_pos A,abs_of_nonneg (sub_nonneg.mpr Y),←Real.exp_add]
  congr 1;ring

lemma kernel_right{a x y:ℝ}(A:0<a)(Y:x≤y):
    kernel a x y=exp (a*x)*exp (-a*y):=by
  unfold kernel
  rw [abs_of_nonpos (sub_nonpos.mpr Y),abs_of_pos A,←Real.exp_add]
  congr 1;ring

lemma actual_value{a:ℝ}(A:0<a){h:ℝ→ℝ}(I:Integrable h)(x:ℝ):
    value a h x=(exp (-a*x)*left a h x+exp (a*x)*right a h x)/(2*a):=by
  have L:(∫y in Iic x,kernel a x y*h y)=exp (-a*x)*left a h x:=by
    unfold left
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Iic
    intro y Y
    change kernel a x y*h y=exp (-a*x)*(exp (a*y)*h y)
    rw [kernel_left A Y];ring
  have R:(∫y in Ioi x,kernel a x y*h y)=exp (a*x)*right a h x:=by
    unfold right
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y Y
    change kernel a x y*h y=exp (a*x)*(exp (-a*y)*h y)
    rw [kernel_right A Y.le];ring
  have E:Integrable (fun y=>kernel a x y*h y):=convolution_integrable a x I
  have Z:=intervalIntegral.integral_Iic_add_Ioi (b:=x) E.integrableOn E.integrableOn
  change (∫y in Iic x,kernel a x y*h y)+(∫y in Ioi x,kernel a x y*h y)=∫y,kernel a x y*h y at Z
  unfold value
  rw [←Z,L,R]

theorem left_jet{a:ℝ}(A:0<a){h:ℝ→ℝ}(H:Continuous h)(I:Integrable h)(x:ℝ):
    HasDerivAt (left a h) (exp (a*x)*h x) x:=by
  have C:Continuous (fun y:ℝ=>exp (a*y)*h y):=by fun_prop
  have E:(left a h)=(fun z=>left a h x+∫y in x..z,exp (a*y)*h y):=by
    funext z
    have R:=intervalIntegral.integral_Iic_sub_Iic (left_int A I x) (left_int A I z)
    change left a h z-left a h x=∫y in x..z,exp (a*y)*h y at R
    linarith only [R]
  rw [E]
  exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable x x) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_add _

theorem right_jet{a:ℝ}(A:0<a){h:ℝ→ℝ}(H:Continuous h)(I:Integrable h)(x:ℝ):
    HasDerivAt (right a h) (-exp (-a*x)*h x) x:=by
  have C:Continuous (fun y:ℝ=>exp (-a*y)*h y):=by fun_prop
  have E:(right a h)=(fun z=>right a h x-∫y in x..z,exp (-a*y)*h y):=by
    funext z
    have R:=intervalIntegral.integral_Ioi_sub_Ioi' (right_int A I x) (right_int A I z)
    change right a h x-right a h z=∫y in x..z,exp (-a*y)*h y at R
    linarith only [R]
  rw [E]
  convert (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable x x) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_sub (right a h x) using 1
  ring

lemma exp_pair(a x:ℝ):exp (-a*x)*exp (a*x)=1:=by rw [←exp_add,show -a*x+a*x=0 by ring,exp_zero]

theorem value_jet{a:ℝ}(A:0<a){h:ℝ→ℝ}(H:Continuous h)(I:Integrable h)(x:ℝ):
    HasDerivAt (value a h) (slope a h x) x:=by
  have EL:HasDerivAt (fun z:ℝ=>exp (-a*z)) (-a*exp (-a*x)) x:=by
    convert ((hasDerivAt_id' x).const_mul (-a)).exp using 1 <;>simp [mul_comm]
  have ER:HasDerivAt (fun z:ℝ=>exp (a*z)) (a*exp (a*x)) x:=by
    convert ((hasDerivAt_id' x).const_mul a).exp using 1 <;>simp [mul_comm]
  have L:=EL.mul (left_jet A H I x)
  have R:=ER.mul (right_jet A H I x)
  have J: value a h=(fun z=>(exp (-a*z)*left a h z+exp (a*z)*right a h z)/(2*a)):=funext (actual_value A I)
  rw [J,slope]
  convert (L.add R).div_const (2*a) using 1
  try simp only [Pi.add_apply,Pi.mul_apply]
  field_simp [A.ne'] <;>ring

theorem slope_jet{a:ℝ}(A:0<a){h:ℝ→ℝ}(H:Continuous h)(I:Integrable h)(x:ℝ):
    HasDerivAt (slope a h) (a^2*value a h x-h x) x:=by
  have EL:HasDerivAt (fun z:ℝ=>exp (-a*z)) (-a*exp (-a*x)) x:=by
    convert ((hasDerivAt_id' x).const_mul (-a)).exp using 1 <;>simp [mul_comm]
  have ER:HasDerivAt (fun z:ℝ=>exp (a*z)) (a*exp (a*x)) x:=by
    convert ((hasDerivAt_id' x).const_mul a).exp using 1 <;>simp [mul_comm]
  have L:=EL.mul (left_jet A H I x)
  have R:=ER.mul (right_jet A H I x)
  rw [actual_value A I x]
  unfold slope
  convert (L.neg.add R).div_const 2 using 1
  · funext z
    try simp only [Pi.mul_apply,Pi.neg_apply,Pi.add_apply]
    ring
  · try simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply]
    have E:=exp_pair a x
    have E':exp (a*x)*exp (-a*x)=1:=by rw [mul_comm,E]
    have X:exp (-a*x)*(exp (a*x)*h x)=h x:=by rw [←mul_assoc,E,one_mul]
    have Y:exp (a*x)*(-exp (-a*x)*h x)= -h x:=by
      rw [←mul_assoc,mul_neg,E'];ring
    rw [X,Y]
    field_simp [A.ne'] <;>ring

lemma positive_slope_bound{a:ℝ}(A:0<a){h:ℝ→ℝ}(H:∀y,0≤h y)(I:Integrable h)(x:ℝ):
    |slope a h x|≤a*value a h x:=by
  have L:0≤left a h x:=integral_nonneg (fun y=>mul_nonneg (exp_pos _).le (H y))
  have R:0≤right a h x:=integral_nonneg (fun y=>mul_nonneg (exp_pos _).le (H y))
  have U:0≤exp (-a*x)*left a h x:=by positivity
  have V:0≤exp (a*x)*right a h x:=by positivity
  rw [slope,actual_value A I x,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  rw [show a*((exp (-a*x)*left a h x+exp (a*x)*right a h x)/(2*a))=
       (exp (-a*x)*left a h x+exp (a*x)*right a h x)/2 by field_simp [A.ne']]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have E:=abs_sub (exp (a*x)*right a h x) (exp (-a*x)*left a h x)
  rw [abs_of_nonneg U,abs_of_nonneg V] at E
  simpa only [sub_eq_add_neg,add_comm,neg_mul] using E

#print axioms value_jet
#print axioms slope_jet
#print axioms positive_slope_bound
end AdS5CFT4.Localization.LadderBirman.Green
