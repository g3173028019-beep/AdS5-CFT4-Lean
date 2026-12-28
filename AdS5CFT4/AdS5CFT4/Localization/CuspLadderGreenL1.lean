import AdS5CFT4.Localization.CuspLadderGreenJet
/-! True whole-line absolute convolution integrability. The translated
mass of exp(−a|x−y|) is exactly 2/a, and the actual positive or
signed L¹ source is propagated by Fubini, rather than inferring
normalizability from a formal decaying asymptotic. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman.Green

lemma kernel_left_x_int{a:ℝ}(A:0<a)(y:ℝ):
    IntegrableOn (fun x=>kernel a x y) (Iic y):=by
  apply ((integrableOn_exp_mul_Iic A y).mul_const (exp (-a*y))).congr
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x X
  exact (kernel_right A X).symm

lemma kernel_right_x_int{a:ℝ}(A:0<a)(y:ℝ):
    IntegrableOn (fun x=>kernel a x y) (Ioi y):=by
  apply ((integrableOn_exp_mul_Ioi (a:= -a) (neg_lt_zero.mpr A) y).mul_const (exp (a*y))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  exact (kernel_left A X.le).symm

theorem whole_kernel_int{a:ℝ}(A:0<a)(y:ℝ):Integrable (fun x=>kernel a x y):=by
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=y),integrableOn_union]
  exact ⟨kernel_left_x_int A y,kernel_right_x_int A y⟩

lemma kernel_left_x_mass{a:ℝ}(A:0<a)(y:ℝ):
    (∫x in Iic y,kernel a x y)=1/a:=by
  calc
    _=(∫x in Iic y,exp (a*x)*exp (-a*y)):=setIntegral_congr_fun measurableSet_Iic (fun x X=>kernel_right A X)
    _=(exp (a*y)/a)*exp (-a*y):=by rw [integral_mul_const,integral_exp_mul_Iic A]
    _=1/a:=by rw [div_mul_eq_mul_div,mul_comm (exp (a*y)) (exp (-a*y)),exp_pair]

lemma kernel_right_x_mass{a:ℝ}(A:0<a)(y:ℝ):
    (∫x in Ioi y,kernel a x y)=1/a:=by
  calc
    _=(∫x in Ioi y,exp (-a*x)*exp (a*y)):=setIntegral_congr_fun measurableSet_Ioi (fun x X=>kernel_left A X.le)
    _=(-exp (-a*y)/(-a))*exp (a*y):=by rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr A)]
    _=1/a:=by rw [neg_div_neg_eq,div_mul_eq_mul_div,exp_pair]

theorem whole_kernel_mass{a:ℝ}(A:0<a)(y:ℝ):(∫x,kernel a x y)=2/a:=by
  rw [←intervalIntegral.integral_Iic_add_Ioi (kernel_left_x_int A y) (kernel_right_x_int A y),
    kernel_left_x_mass A y,kernel_right_x_mass A y]
  ring

lemma two_kernel_int{a:ℝ}(A:0<a){h:ℝ→ℝ}(H:Continuous h)(I:Integrable h):
    Integrable (fun p:ℝ×ℝ=>kernel a p.1 p.2*h p.2) (volume.prod volume):=by
  have K:Continuous (fun p:ℝ×ℝ=>kernel a p.1 p.2*h p.2):=by unfold kernel;fun_prop
  have L(y:ℝ):Integrable (fun x:ℝ=>kernel a x y*h y) volume:=(whole_kernel_int A y).mul_const (h y)
  have M:∀ᵐy:ℝ ∂volume,Integrable (fun x:ℝ=>kernel a x y*h y) volume:=ae_of_all volume L
  apply (integrable_prod_iff' (μ:=volume) (ν:=volume) K.aestronglyMeasurable).2
  refine ⟨M,?_⟩
  have E:(fun y:ℝ=>∫x,‖kernel a x y*h y‖)=(fun y:ℝ=>(2/a)*‖h y‖):=by
    funext y
    have W(x:ℝ):‖kernel a x y*h y‖=kernel a x y*‖h y‖:=by rw [norm_mul,Real.norm_of_nonneg (kernel_pos a x y).le]
    simp_rw [W]
    rw [integral_mul_const,whole_kernel_mass A]
  rw [E]
  exact I.norm.const_mul _

theorem value_integrable{a:ℝ}(A:0<a){h:ℝ→ℝ}(H:Continuous h)(I:Integrable h):
    Integrable (value a h):=(two_kernel_int A H I).integral_prod_left.div_const _

lemma value_mass{a:ℝ}(A:0<a){h:ℝ→ℝ}(H:Continuous h)(I:Integrable h):
    (∫x,value a h x)=(∫x,h x)/a^2:=by
  unfold value
  rw [integral_div,integral_integral_swap (two_kernel_int A H I)]
  simp_rw [integral_mul_const,whole_kernel_mass A,integral_const_mul]
  field_simp [A.ne'] <;>ring

#print axioms whole_kernel_mass
#print axioms value_integrable
#print axioms value_mass
end AdS5CFT4.Localization.LadderBirman.Green
