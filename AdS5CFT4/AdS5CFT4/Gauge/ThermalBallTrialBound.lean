import AdS5CFT4.Gauge.ThermalBallTrialLimit
/-! Uniform true quadratic-density majorant for the polynomial heated
ball trial, on the entire compactified interval except its endpoints.
The vacuum-subtracted radial integrand is singular before cancellation;
the exact rationalized residual is O(t) uniformly as t→0. This enables
Lebesgue dominated convergence at fixed actual physical shape family. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set Filter MeasureTheory
open scoped Topology
theorem exp_divided_bound {m t:ℝ} (hm:0<m) (ht:t∈Ioo (0:ℝ) 1):
    |(Fexp m t-1)/m|≤1:=by
  have E:=exp_le_one hm.le t
  have S:=shape_abs ht
  rw [abs_of_nonpos (shape_nonpos t)] at S
  have A:=Real.add_one_le_exp (4*m*shape t)
  change 4*m*shape t+1≤Fexp m t at A
  rw [abs_div,abs_of_nonpos (sub_nonpos.mpr E),abs_of_pos hm]
  apply (div_le_iff₀ hm).mpr
  nlinarith [mul_nonneg hm.le (show 0≤shape t+1/5 by linarith)]
theorem middle_bound {m t:ℝ} (hm:0<m) (mh:m≤1/2) (ht:t∈Ioo (0:ℝ) 1):
    |middleCoeff m t|≤10:=by
  have t0:=ht.1.le
  have t1:=ht.2.le
  have t2:t^2≤1:=by simpa using (pow_le_pow_left₀ t0 t1 2)
  have t3:t^3≤1:=by simpa using (pow_le_pow_left₀ t0 t1 3)
  have t4:t^4≤1:=by simpa using (pow_le_pow_left₀ t0 t1 4)
  have d1:|shapeD t|≤1:=(shapeD_bound ht).trans t3
  have d2:|shapeD t|^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) d1 2
  have ep:0<Fexp m t:=by unfold Fexp;positivity
  have e1:=exp_le_one hm.le t
  have A:|2*t*shapeD t+m*t^2*(shapeD t)^2|≤(5/2:ℝ):=by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg t0,abs_of_pos hm,abs_pow]
    norm_num
    have H: 2*t*|shapeD t|≤2:=by
      calc _≤2*t*1:=mul_le_mul_of_nonneg_left d1 (by positivity)
           _≤2:=by linarith
    have J:m*t^2*|shapeD t|^2≤1/2:=by
      calc _≤m*t^2*1:=mul_le_mul_of_nonneg_left d2 (by positivity)
           _≤m*1:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left t2 hm.le
           _≤_:=by simpa only [mul_one] using mh
    rw [sq_abs] at J
    linarith
  have B:|(2*t*shapeD t+m*t^2*(shapeD t)^2)*Fexp m t|≤(5/2:ℝ):=by
    rw [abs_mul,abs_of_pos ep]
    calc _≤(5/2:ℝ)*Fexp m t:=mul_le_mul_of_nonneg_right A ep.le
         _≤_:=by linarith
  have C:|t^4*Fexp m t|≤1:=by
    rw [abs_of_nonneg (mul_nonneg (by positivity) ep.le)]
    calc _≤1*Fexp m t:=mul_le_mul_of_nonneg_right t4 ep.le
         _≤_:=by simpa using e1
  have D:1/2≤1-m*t^4*Fexp m t:=by
    have H:massLoad m t (trial m t)=m*t^4*Fexp m t:=by
      unfold massLoad Fexp trial
      rw [show 4*(m*shape t)=4*m*shape t by ring];ring
    have K:massLoad m t (trial m t)≤m:=(load_le hm.le ht).2
    rw [H] at K;linarith
  have P:0<1-m*t^4*Fexp m t:=by linarith
  unfold middleCoeff
  rw [abs_div,abs_of_pos P]
  apply (div_le_iff₀ P).mpr
  have N:=abs_add_le ((2*t*shapeD t+m*t^2*(shapeD t)^2)*Fexp m t+(Fexp m t-1)/m) (t^4*Fexp m t)
  have N2:=abs_add_le ((2*t*shapeD t+m*t^2*(shapeD t)^2)*Fexp m t) ((Fexp m t-1)/m)
  linarith [exp_divided_bound hm ht]
theorem quadratic_bound {m t:ℝ} (hm:0<m) (mh:m≤1/2) (ht:t∈Ioo (0:ℝ) 1):
    |quadraticInside m t|≤11*t^4:=by
  have t0:=ht.1.le
  have t2:t^2≤1:=by simpa using (pow_le_pow_left₀ t0 ht.2.le 2)
  have A:0≤1-t^2:=sub_nonneg.mpr t2
  have d2:|shapeD t|^2≤(t^3)^2:=pow_le_pow_left₀ (abs_nonneg _) (shapeD_bound ht) 2
  have d4:|shapeD t|^2≤t^4:=by
    apply d2.trans
    calc (t^3)^2=t^4*t^2:=by ring
         _≤t^4*1:=mul_le_mul_of_nonneg_left t2 (by positivity)
         _=_:=by ring
  have N:|(shapeD t)^2+t^4*middleCoeff m t|≤11*t^4:=by
    refine (abs_add_le _ _).trans ?_
    rw [abs_pow,abs_mul,abs_of_nonneg (by positivity :0≤t^4)]
    have H:=mul_le_mul_of_nonneg_left (middle_bound hm mh ht) (show 0≤t^4 by positivity)
    linarith
  unfold quadraticInside
  rw [abs_mul,abs_of_nonneg A]
  calc _≤(1-t^2)*(11*t^4):=mul_le_mul_of_nonneg_left N A
       _≤1*(11*t^4):=mul_le_mul_of_nonneg_right (by linarith [sq_nonneg t]) (by positivity)
       _=_:=by ring
theorem lin_bound {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):0≤linCoeff t ∧ linCoeff t≤t^4:=by
  have A:0≤1-t^2:=(sqrt_pos.mp (ang_pos ht)).le
  unfold linCoeff
  refine ⟨by positivity,?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1-t^2≤1 by linarith [sq_nonneg t]) (by positivity :0≤t^4)
theorem residual_bound {m t:ℝ} (hm:0<m) (mh:m≤1/2) (ht:t∈Ioo (0:ℝ) 1):
    |residual2 m t|≤20*t^4:=by
  let S:=sqrt (trialG m t)+1
  have S0:0<S:=by positivity
  have S1:1≤S:=by unfold S;linarith [sqrt_nonneg (trialG m t)]
  have a0:0≤linCoeff t:=(lin_bound ht).1
  have a1:linCoeff t≤t^4:=(lin_bound ht).2
  have B:=quadratic_bound hm mh ht
  have t4:t^4≤1:=by simpa using (pow_le_pow_left₀ ht.1.le ht.2.le 4)
  have H:|quadraticInside m t/S|≤11*t^4:=by
    rw [abs_div,abs_of_pos S0]
    apply (div_le_iff₀ S0).mpr
    exact B.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left S1 (show 0≤11*t^4 by positivity))
  have Q:|linCoeff t+m*quadraticInside m t|≤13/2:=by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg a0,abs_mul,abs_of_pos hm]
    have X:|quadraticInside m t|≤11:=B.trans (by linarith)
    have Y:m*|quadraticInside m t|≤11/2:=
      (mul_le_mul_of_nonneg_left X hm.le).trans (by linarith)
    linarith
  have Z:|linCoeff t*(linCoeff t+m*quadraticInside m t)/(2*S^2)|≤7*t^4:=by
    rw [abs_div,abs_mul,abs_of_nonneg a0,abs_of_pos (show 0<2*S^2 by positivity)]
    apply (div_le_iff₀ (show 0<2*S^2 by positivity)).mpr
    calc _≤linCoeff t*(13/2):=mul_le_mul_of_nonneg_left Q a0
         _≤t^4*(13/2):=mul_le_mul_of_nonneg_right a1 (by norm_num)
         _≤7*t^4*(2*S^2):=by
            have V:1≤S^2:=by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one S1 2
            nlinarith [mul_nonneg (show 0≤t^4 by positivity) (sub_nonneg.mpr V)]
  unfold residual2
  change |quadraticInside m t/S-linCoeff t*(linCoeff t+m*quadraticInside m t)/(2*S^2)|≤20*t^4
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith [sq_nonneg (t^2)]
theorem trial_second_majorant {m t:ℝ} (hm:0<m) (mh:m≤1/2) (ht:t∈Ioo (0:ℝ) 1):
    ‖trialSecond m t‖≤20*t:=by
  have a1:ang t≤1:=by
    unfold ang
    exact (sqrt_le_left zero_le_one).mpr (by linarith [sq_nonneg t])
  have a0:0≤ang t:=sqrt_nonneg _
  unfold trialSecond angularWeight
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg a0 (by positivity [ht.1]))]
  calc _≤ang t/t^3*(20*t^4):=mul_le_mul_of_nonneg_left (residual_bound hm mh ht) (by positivity [ht.1])
       _≤1/t^3*(20*t^4):=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a1 (by positivity [ht.1])) (by positivity)
       _=_:=by field_simp [ht.1.ne'] <;>ring
#print axioms middle_bound
#print axioms trial_second_majorant
end AdS5CFT4.Gauge.ThermalBall
