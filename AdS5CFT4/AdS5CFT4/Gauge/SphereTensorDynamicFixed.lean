import AdS5CFT4.Gauge.SphereTensorComplexAverage
/-! Uniform exterior contraction for a>8, |lam|<1, lam=−iωH.
The static angular term is evaluated with actual complex profile
averaging, and the time derivative term by the previously checked
bounded integral operator. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor.Dynamic
open AdS5CFT4.Gauge.ShearVolterra (Seg integralOp op_sub op_bound operator_cont)
open Real Complex Filter Set
open scoped Topology NNReal
def den(a:ℝ)(z:Seg):ℝ:=a+(a+1)*(z:ℝ)^2
lemma den_ge {a:ℝ}(ha:0<a)(z:Seg):a≤den a z:=by unfold den;nlinarith
def angCoef(a:ℝ)(z:Seg):ℝ:=4*(z:ℝ)/den a z
def freqDen(a:ℝ)(z:Seg):ℝ:=(1+z)*den a z
def freqNum(z:Seg):ℝ:=1+(z:ℝ)+z^2
lemma fd_ge {a:ℝ}(ha:0<a)(z:Seg):a≤freqDen a z:=by
  have D:=den_ge ha z
  unfold freqDen
  nlinarith [mul_nonneg z.property.1 (show 0≤den a z from (ha.le.trans D))]
lemma ac_bound {a:ℝ}(ha:0<a)(z:Seg):0≤angCoef a z ∧ angCoef a z≤4/a:=by
  have D:=den_ge ha z
  unfold angCoef
  constructor
  · positivity [z.property.1,ha.trans_le D]
  · apply (div_le_div_iff₀ (ha.trans_le D) ha).2
    nlinarith [mul_le_mul_of_nonneg_right z.property.2 ha.le]
lemma fn_bound(z:Seg):0≤freqNum z ∧ freqNum z≤3:=by
  unfold freqNum
  constructor
  · positivity [z.property.1]
  · nlinarith [mul_le_mul_of_nonneg_left z.property.2 z.property.1,z.property.1,z.property.2]
def dyn(a:ℝ)(ha:0<a)(lam:ℂ)(w:CSpace):CSpace where
  toFun z := -(angCoef a z:ℂ)*avg w z+lam*((freqNum z:ℂ)-integralOp w z)/(freqDen a z:ℂ)
  continuous_toFun := by
    have D:Continuous (den a):=by unfold den;fun_prop
    have AC:Continuous (angCoef a):=by unfold angCoef;fun_prop (disch:=intro z;exact (ha.trans_le (den_ge ha z)).ne')
    have FD:Continuous (freqDen a):=by unfold freqDen;fun_prop
    have FN:Continuous freqNum:=by unfold freqNum;fun_prop
    exact ((Complex.continuous_ofReal.comp AC).neg.mul (avg_cont w)).add
      ((continuous_const.mul ((Complex.continuous_ofReal.comp FN).sub (operator_cont w))).div
        (Complex.continuous_ofReal.comp FD) (fun z=>Complex.ofReal_ne_zero.mpr (ha.trans_le (fd_ge ha z)).ne'))
theorem dyn_bound {a:ℝ}(ha:0<a)(lam:ℂ)(w v:CSpace):
    ‖dyn a ha lam w-dyn a ha lam v‖≤(4/a+2*‖lam‖/a)*‖w-v‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖-(angCoef a z:ℂ)*avg w z+lam*((freqNum z:ℂ)-integralOp w z)/(freqDen a z:ℂ)-
    (-(angCoef a z:ℂ)*avg v z+lam*((freqNum z:ℂ)-integralOp v z)/(freqDen a z:ℂ))‖≤_
  rw [show -(angCoef a z:ℂ)*avg w z+lam*((freqNum z:ℂ)-integralOp w z)/(freqDen a z:ℂ)-
    (-(angCoef a z:ℂ)*avg v z+lam*((freqNum z:ℂ)-integralOp v z)/(freqDen a z:ℂ))=
    -(angCoef a z:ℂ)*(avg w z-avg v z) + (-lam)*integralOp (w-v) z/(freqDen a z:ℂ) by rw [op_sub];ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ac_bound ha z).1,
    norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ha.trans_le (fd_ge ha z))]
  have A:=mul_le_mul (ac_bound ha z).2 (avg_diff_bound w v z) (norm_nonneg _) (by positivity:0≤4/a)
  have B:‖lam‖*‖integralOp (w-v) z‖/freqDen a z≤2*‖lam‖/a*‖w-v‖:=by
    calc
      _≤‖lam‖*‖integralOp (w-v) z‖/a:=div_le_div_of_nonneg_left (by positivity) ha (fd_ge ha z)
      _≤‖lam‖*(2*‖w-v‖)/a:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (op_bound _ _) (norm_nonneg _)) ha.le
      _=_:=by ring
  linarith
theorem dyn_contract {a:ℝ}(h:8<a){lam:ℂ}(hl:‖lam‖<1):ContractingWith (3/4:ℝ≥0) (dyn a (by linarith) lam):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro w v
  rw [dist_eq_norm,dist_eq_norm]
  apply (dyn_bound (by linarith) lam w v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change 4/a+2*‖lam‖/a≤3/4
  rw [←add_div]
  apply (div_le_iff₀ (by linarith:0<a)).2
  linarith
def slope(a:ℝ)(h:8<a)(lam:ℂ):CSpace:=if H:‖lam‖<1 then (dyn_contract h H).fixedPoint else 0
theorem slope_fixed {a:ℝ}(h:8<a){lam:ℂ}(H:‖lam‖<1):dyn a (by linarith) lam (slope a h lam)=slope a h lam:=by
  unfold slope;rw [dif_pos H];exact (dyn_contract h H).fixedPoint_isFixedPt
theorem slope_unique {a:ℝ}(h:8<a){lam:ℂ}(H:‖lam‖<1){w:CSpace}
    (E:dyn a (by linarith) lam w=w):w=slope a h lam:=by
  unfold slope;rw [dif_pos H];exact (dyn_contract h H).fixedPoint_unique E
theorem dyn_parameter {a:ℝ}(ha:0<a)(lam:ℂ)(w:CSpace):
    ‖dyn a ha lam w-dyn a ha 0 w‖≤‖lam‖*(3+2*‖w‖)/a:=by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖-(angCoef a z:ℂ)*avg w z+lam*((freqNum z:ℂ)-integralOp w z)/(freqDen a z:ℂ)-
    (-(angCoef a z:ℂ)*avg w z+0*((freqNum z:ℂ)-integralOp w z)/(freqDen a z:ℂ))‖≤_
  rw [show -(angCoef a z:ℂ)*avg w z+lam*((freqNum z:ℂ)-integralOp w z)/(freqDen a z:ℂ)-
    (-(angCoef a z:ℂ)*avg w z+0*((freqNum z:ℂ)-integralOp w z)/(freqDen a z:ℂ))=
    lam*((freqNum z:ℂ)-integralOp w z)/(freqDen a z:ℂ) by ring,norm_div,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ha.trans_le (fd_ge ha z))]
  have B:‖(freqNum z:ℂ)-integralOp w z‖≤3+2*‖w‖:=by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fn_bound _).1]
    linarith [(fn_bound z).2,op_bound w z]
  calc
    _≤‖lam‖*‖(freqNum z:ℂ)-integralOp w z‖/a:=div_le_div_of_nonneg_left (by positivity) ha (fd_ge ha z)
    _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left B (norm_nonneg _)) ha.le
theorem slope_at_zero {a:ℝ}(h:8<a){lam:ℂ}(H:‖lam‖<1):
    ‖slope a h lam-slope a h 0‖≤4*‖lam‖*(3+2*‖slope a h 0‖)/a:=by
  let w:=slope a h lam
  let v:=slope a h 0
  have W:dyn a (by linarith:0<a) lam w=w:=slope_fixed h H
  have V:dyn a (by linarith:0<a) 0 v=v:=slope_fixed h (by norm_num)
  have E:‖w-v‖≤3/4*‖w-v‖+‖lam‖*(3+2*‖v‖)/a:=by
    calc
      _=‖(dyn a (by linarith) lam w-dyn a (by linarith) lam v)+(dyn a (by linarith) lam v-dyn a (by linarith) 0 v)‖:=by rw [W,V];congr 1;abel
      _≤_+_:=norm_add_le _ _
      _≤_:=by
        apply add_le_add _ (dyn_parameter (by linarith) lam v)
        simpa [dist_eq_norm] using (dyn_contract h H).2.dist_le_mul w v
  change ‖w-v‖≤_
  linear_combination 4*E
#print axioms dyn_bound
#print axioms slope_at_zero
end AdS5CFT4.Gauge.SphereTensor.Dynamic
