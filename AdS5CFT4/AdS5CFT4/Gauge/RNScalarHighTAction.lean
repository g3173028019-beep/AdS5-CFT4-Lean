import AdS5CFT4.Gauge.RNScalarHighTPhysical
/-! The actual positive-temperature weak-charge static Hessian
bound on any compact Dirichlet interval of the RN exterior.
The inverse radial coordinate is a genuine orientation-reversing
substitution with actual field derivatives; no formal integration
over an infinite boundary or horizon is needed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Set MeasureTheory Filter
open scoped Interval Topology
open AdS5CFT4.Moduli.Charge
theorem bare_continuous {e q l r:ℝ} (l0:0<l) (r1:r<1) (e0:0≤e) (e1:e<1)
    {Y DY:ℝ→ℝ} (C:ContinuousOn Y (Icc l r)) (CD:ContinuousOn DY (Icc l r)):
    ContinuousOn (fun x=>bareDimensionless e q x (Y x) (DY x)) (Icc l r):=by
  have P:ContinuousOn (blackWeight e) (Icc l r):=by unfold blackWeight;fun_prop
  have X:ContinuousOn (fun x:ℝ=>x) (Icc l r):=continuous_id.continuousOn
  have Z:ContinuousOn (fun x:ℝ=>3*e*q^2*x*(1-x^2)^2/blackWeight e x) (Icc l r):=
    ((X.const_mul (3*e*q^2)).mul ((continuousOn_const.sub (X.pow 2)).pow 2)).div
      P (fun x hx=>(blackWeight_pos e0 e1 ⟨l0.trans_le hx.1,hx.2.trans_lt r1⟩).ne')
  have N(x:ℝ)(hx:x∈Icc l r):x≠0:=(l0.trans_le hx.1).ne'
  unfold bareDimensionless
  exact (((P.div X N).mul (((C.const_mul 2).add (X.mul CD)).pow 2)).sub
    ((continuousOn_const.div X N).mul (C.pow 2))).sub (Z.mul (C.pow 2))
theorem actual_scaled_interval {L H a q l r:ℝ} (lp:0<L) (hp:0<H) (l0:0<l) (hl:l≤r) (r1:r<1)
    (e1:eCharge L H a<1) {Y DY:ℝ→ℝ} (C:ContinuousOn Y (Icc l r)) (CD:ContinuousOn DY (Icc l r)):
    (∫u in invRadius H r..invRadius H l,
      radialDensity L H a q (massSquared L) u (testCore H Y u) (testCoreD H Y DY u))=
      (∫x in l..r,bareDimensionless (eCharge L H a) q x (Y x) (DY x))/L^5:=by
  let f:=fun x=>invRadius H x
  let g:=fun u=>radialDensity L H a q (massSquared L) u (testCore H Y u) (testCoreD H Y DY u)
  let k:=fun x=>bareDimensionless (eCharge L H a) q x (Y x) (DY x)
  have U:ContinuousOn (fun u:ℝ=>H/u) (Ioi (0:ℝ)):=
    continuousOn_const.div continuous_id.continuousOn (fun u hu=>(show 0<u from hu).ne')
  have pos(u:ℝ)(hu:u∈f '' uIcc l r):0<u:=by
    obtain ⟨x,hx,rfl⟩:=hu
    rw [uIcc_of_le hl] at hx
    exact div_pos hp (l0.trans_le hx.1)
  have M:MapsTo (fun u:ℝ=>H/u) (f '' uIcc l r) (Icc l r):=by
    intro u hu
    obtain ⟨x,hx,rfl⟩:=hu
    rw [uIcc_of_le hl] at hx
    unfold f invRadius
    have E:H/(H/x)=x:=by field_simp [hp.ne',(l0.trans_le hx.1).ne']
    change H/(H/x)∈Icc l r
    rw [E]
    exact hx
  have V:ContinuousOn (fun u:ℝ=>H/u) (f '' uIcc l r):=U.mono pos
  have K:ContinuousOn k (Icc l r):=bare_continuous l0 r1 (e_nonneg hp) e1 C CD
  have gC:ContinuousOn g (f '' uIcc l r):=by
    have V' := (K.comp V M).div_const (L^5)
    apply (V'.mul ((V.pow 2).div_const H)).congr
    intro u hu
    obtain ⟨x,hx,rfl⟩:=hu
    rw [uIcc_of_le hl] at hx
    have xp:0<x:=l0.trans_le hx.1
    have h:x∈Ioo (0:ℝ) 1:=⟨xp,hx.2.trans_lt r1⟩
    have E:H/f x=x:=by unfold f invRadius;field_simp [hp.ne',xp.ne']
    change g (f x) = k (H/f x)/L^5*((H/f x)^2/H)
    rw [E]
    have G:=actual_scaled_density lp hp h e1 q Y DY
    change g (f x)*(H/x^2)=k x/L^5 at G
    calc g (f x)=k x/L^5/(H/x^2):=(eq_div_iff (div_ne_zero hp.ne' (pow_ne_zero _ xp.ne'))).mpr G
         _=k x/L^5*(x^2/H):=by field_simp [hp.ne',xp.ne',lp.ne'] <;>ring
  have Dc:ContinuousOn (fun x:ℝ=> -H/x^2) (uIcc l r):=by
    apply continuousOn_const.div ((continuous_id.pow 2).continuousOn)
    intro x hx
    rw [uIcc_of_le hl] at hx
    change x^2≠0
    exact pow_ne_zero _ (l0.trans_le hx.1).ne'
  have S:=intervalIntegral.integral_comp_mul_deriv' (f:=f) (g:=g)
    (fun x hx=>invRadius_jet (l0.trans_le ((uIcc_of_le hl ▸ hx).1))) Dc gC
  have K0:(∫x in l..r,(g ∘ f) x*(-H/x^2))=
    -((∫x in l..r,k x)/L^5):=by
    rw [←intervalIntegral.integral_div,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hl] at hx
    have G:=actual_scaled_density lp hp ⟨l0.trans_le hx.1,hx.2.trans_lt r1⟩ e1 q Y DY
    change g (f x)*(H/x^2)=k x/L^5 at G
    change g (f x)*(-H/x^2)= -(k x/L^5)
    linear_combination -G
  have R:(∫u in f l..f r,g u)= -(∫u in f r..f l,g u):=intervalIntegral.integral_symm (f r) (f l)
  rw [K0,R] at S
  exact (neg_injective S).symm
theorem actual_core_derivative {H l r:ℝ} (hp:0<H) (l0:0<l) (r0:0<r) {Y DY:ℝ→ℝ}
    (D:∀x∈Ioo l r,HasDerivAt Y (DY x) x) {u:ℝ} (hu:u∈Ioo (invRadius H r) (invRadius H l)):
    deriv (testCore H Y) u=testCoreD H Y DY u:=by
  have up:0<u:=(div_pos hp r0).trans hu.1
  have X:H/u∈Ioo l r:=by
    constructor
    · apply (lt_div_iff₀ up).mpr
      have E:= (lt_div_iff₀ l0).mp hu.2
      simpa [mul_comm] using E
    · apply (div_lt_iff₀ up).mpr
      have E:= (div_lt_iff₀ r0).mp hu.1
      simpa [mul_comm] using E
  exact (testCore_jet up (D _ X)).deriv
theorem highT_physical_test {L H a l r:ℝ} (lp:0<L) (hp:0<H) (l0:0<l) (hl:l≤r) (r1:r<1)
    (e8:eCharge L H a≤1/8) {Y DY:ℝ→ℝ} (yl:Y l=0) (yr:Y r=0)
    (C:ContinuousOn Y (Icc l r)) (CD:ContinuousOn DY (Icc l r))
    (D:∀x∈Ioo l r,HasDerivAt Y (DY x) x) (nonzero:∃s∈Ioo l r,Y s≠0):
    0<∫u in invRadius H r..invRadius H l,
      radialDensity L H a diagonalCharge (massSquared L) u (testCore H Y u) (testCoreD H Y DY u):=by
  have e1:eCharge L H a<1:=e8.trans_lt (by norm_num)
  rw [actual_scaled_interval lp hp l0 hl r1 e1 C CD,bare_charge_integral l0 hl yl yr C CD D (e_nonneg hp) e1 r1]
  exact div_pos (strict_highT_coercive (e_nonneg hp) e8 diagonal_charge_sq l0 hl r1 yl yr C CD D nonzero) (by positivity)
theorem highT_uniform_margin {e:ℝ} (e0:0≤e) (e8:e≤1/8):
    17/56≤lowerCoefficient e diagonalCharge:=by
  have P:0<1-e:=by linarith
  have E:4*e/(1-e)≤4/7:=by
    apply (div_le_iff₀ P).mpr
    linarith
  unfold lowerCoefficient
  rw [diagonal_charge_sq,show 3*e*(4/3)=4*e by ring]
  linarith
theorem actual_highT_coercive_margin {L H a l r:ℝ} (lp:0<L) (hp:0<H) (l0:0<l) (hl:l≤r) (r1:r<1)
    (e8:eCharge L H a≤1/8) {Y DY:ℝ→ℝ} (yl:Y l=0) (yr:Y r=0)
    (C:ContinuousOn Y (Icc l r)) (CD:ContinuousOn DY (Icc l r))
    (D:∀x∈Ioo l r,HasDerivAt Y (DY x) x):
    17/(56*L^5)*(∫x in l..r,x*(Y x)^2)≤∫u in invRadius H r..invRadius H l,
      radialDensity L H a diagonalCharge (massSquared L) u (testCore H Y u) (testCoreD H Y DY u):=by
  have e1:eCharge L H a<1:=e8.trans_lt (by norm_num)
  rw [actual_scaled_interval lp hp l0 hl r1 e1 C CD,bare_charge_integral l0 hl yl yr C CD D (e_nonneg hp) e1 r1]
  have I:0≤∫x in l..r,x*(Y x)^2:=by
    apply intervalIntegral.integral_nonneg hl
    intro x hx
    exact mul_nonneg (l0.trans_le hx.1).le (sq_nonneg _)
  have A:=mul_le_mul_of_nonneg_right (highT_uniform_margin (e_nonneg hp) e8) I
  have B:=charged_coercive (q:=diagonalCharge) (e_nonneg hp) e1 l0 hl r1 yl yr C CD D
  calc _=((17/56)*(∫x in l..r,x*(Y x)^2))/L^5:=by ring
       _≤_:=div_le_div_of_nonneg_right (A.trans B) (by positivity)
#print axioms actual_highT_coercive_margin
def shapeFromField (H:ℝ) (f:ℝ→ℝ) (x:ℝ):ℝ:=(H/x)^2*f (H/x)
theorem shape_inverse_all {H u:ℝ} (hp:0<H) (up:0<u) (f:ℝ→ℝ):
    testCore H (shapeFromField H f) u=f u:=by
  unfold testCore shapeFromField
  have E:H/(H/u)=u:=by field_simp [hp.ne',up.ne']
  rw [E]
  field_simp [up.ne']
theorem weak_raw_density {L H a u:ℝ} (lp:0<L) (hp:0<H) (hu:H<u) (e1:eCharge L H a<1) (q M2 value slope:ℝ):
    rawDensity L u (exteriorF L H a u) q (Aphys L H a u) M2 value slope=
      radialDensity L H a q M2 u value slope:=by
  unfold rawDensity
  rw [actual_volume lp (hp.trans hu) (weak_exterior_pos lp hp hu e1)]
  simp only [Fin.sum_univ_succ,staticInverse,Matrix.diagonal_apply,ite_true,scalarCovJet]
  norm_num [time_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold radialDensity
  ring
theorem actual_highT_20prime_static {L H a l r:ℝ} (lp:0<L) (hp:0<H) (l0:0<l) (hl:l≤r) (r1:r<1)
    (e8:eCharge L H a≤1/8) {Y DY:ℝ→ℝ} (yl:Y l=0) (yr:Y r=0)
    (C:ContinuousOn Y (Icc l r)) (CD:ContinuousOn DY (Icc l r))
    (D:∀x∈Ioo l r,HasDerivAt Y (DY x) x) (nonzero:∃s∈Ioo l r,Y s≠0):
    0<Tcharged L H a ∧ 0<∫u in invRadius H r..invRadius H l,
      rawDensity L u (exteriorF L H a u) diagonalCharge (Aphys L H a u) (massSquared L)
        (testCore H Y u) (deriv (testCore H Y) u):=by
  have r0:0<r:=l0.trans_le hl
  have e1:eCharge L H a<1:=e8.trans_lt (by norm_num)
  have H2:0<3*H^6:=by positivity
  have E:a^2*L^2≤(1/8)*(3*H^6):=(div_le_iff₀ H2).mp e8
  have T:0<Tcharged L H a:=(temperature_range lp hp a).1.mpr (by nlinarith [pow_pos hp 6])
  refine ⟨T,?_⟩
  have order:invRadius H r ≤ invRadius H l:=by
    unfold invRadius;exact div_le_div_of_nonneg_left hp.le l0 hl
  have EQ:∀u∈Ioo (invRadius H r) (invRadius H l),
      rawDensity L u (exteriorF L H a u) diagonalCharge (Aphys L H a u) (massSquared L)
        (testCore H Y u) (deriv (testCore H Y) u)=
      radialDensity L H a diagonalCharge (massSquared L) u (testCore H Y u) (testCoreD H Y DY u):=by
    intro u hu
    have Hlo:H < invRadius H r:=by unfold invRadius;exact (lt_div_iff₀ r0).mpr (by nlinarith [mul_lt_mul_of_pos_left r1 hp])
    rw [weak_raw_density lp hp (Hlo.trans hu.1) e1,actual_core_derivative hp l0 r0 D hu]
  rw [intervalIntegral.integral_congr_Ioo_of_le order EQ]
  exact highT_physical_test lp hp l0 hl r1 e8 yl yr C CD D nonzero
#print axioms actual_highT_20prime_static
#print axioms actual_scaled_interval
#print axioms highT_physical_test
end AdS5CFT4.Gauge.RNScalar

