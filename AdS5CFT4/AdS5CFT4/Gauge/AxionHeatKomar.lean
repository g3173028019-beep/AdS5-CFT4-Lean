import AdS5CFT4.Gauge.AxionHeatDC
/-! Literal Komar two-form of the physical heat source, linear
in the perturbation parameter. The conserved Wronskian above
is the *actual* gravitational radial heat component, not a
chosen conserved functional. Boundary holographic readout and
magnetization subtraction are explicit (neutral homogeneous case). -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionHeat
open Real Matrix
open AdS5CFT4.Gauge.MagneticHot
open AdS5CFT4.Gauge.AxionPlasma (Regular)

def localMetric(n z w dn dz br bt dbr dbt btt brt r t ε:ℝ):Matrix I I ℝ:=
  metric (n+dn*r) (z+dz*r) w (ε*(br+dbr*r+brt*t)) (ε*(bt+dbt*r+btt*t))
def kOne(n z w dn dz br bt dbr dbt btt brt r t ε:ℝ)(i:I):ℝ:=
  localMetric n z w dn dz br bt dbr dbt btt brt r t ε 1 i
def localD(n z w dn dz br bt dbr dbt btt brt ε:ℝ)(i j:I):ℝ:=
  ((if i=0 then deriv (fun r=>kOne n z w dn dz br bt dbr dbt btt brt r 0 ε j) 0
    else if i=1 then deriv (fun t=>kOne n z w dn dz br bt dbr dbt btt brt 0 t ε j) 0 else 0))-
  ((if j=0 then deriv (fun r=>kOne n z w dn dz br bt dbr dbt btt brt r 0 ε i) 0
    else if j=1 then deriv (fun t=>kOne n z w dn dz br bt dbr dbt btt brt 0 t ε i) 0 else 0))

def dK(n z dn dz br bt dbt btt ε:ℝ):Matrix I I ℝ:=
  let A:= -2*n*dn+2*z*dz*(ε*bt)^2+2*z^2*ε^2*bt*dbt-z^2*ε^2*btt*br-z^2*ε^2*bt*0
  let B:= 2*z*dz*ε*bt+z^2*ε*dbt
  let C:=z^2*ε*btt
  !![0,A,B,0,0;-A,0,C,0,0;-B,-C,0,0,0;0,0,0,0,0;0,0,0,0,0]

/-- The required source has no explicit time dependence in B_r,
so brt=0. Derivatives of the actual Killing one-form k_flat are
computed before dropping higher perturbation orders. -/
theorem actual_dK(n z w dn dz br bt dbr dbt btt ε:ℝ)(i j:I):
    localD n z w dn dz br bt dbr dbt btt 0 ε i j=dK n z dn dz br bt dbt btt ε i j:=by
  have nz:=((hasDerivAt_id (0:ℝ)).const_mul dn).const_add n
  have zz:=((hasDerivAt_id (0:ℝ)).const_mul dz).const_add z
  have brj:=((hasDerivAt_id (0:ℝ)).const_mul dbr).const_add br
  have btj:=((hasDerivAt_id (0:ℝ)).const_mul dbt).const_add bt
  have bttj:=((hasDerivAt_id (0:ℝ)).const_mul btt).const_add bt
  have R0:=(((zz.fun_pow 2).fun_mul btj).fun_mul brj).const_mul (ε^2)
  have R1:HasDerivAt (fun r=>-(n+dn*r)^2+(z+dz*r)^2*(ε*(bt+dbt*r))^2)
      (-2*n*dn+2*z*dz*ε^2*bt^2+2*z^2*ε^2*bt*dbt) 0:=by
    convert ((nz.fun_pow 2).neg.fun_add (((zz.fun_pow 2).fun_mul (btj.fun_pow 2)).const_mul (ε^2))) using 1
    · funext r;simp only [id_eq,Pi.pow_apply,Pi.neg_apply];ring
    · norm_num <;>ring
  have R2:=((zz.fun_pow 2).fun_mul btj).const_mul ε
  have R:∀j:I, HasDerivAt (fun r=>kOne n z w dn dz br bt dbr dbt btt 0 r 0 ε j)
      (if j=0 then 2*z*dz*ε^2*bt*br+z^2*ε^2*(dbt*br+bt*dbr)
       else if j=1 then -2*n*dn+2*z*dz*ε^2*bt^2+2*z^2*ε^2*bt*dbt
       else if j=2 then 2*z*dz*ε*bt+z^2*ε*dbt else 0) 0:=by
    intro j;fin_cases j
    · simp only [kOne,localMetric,metric];norm_num
      convert R0 using 1
      · funext r;norm_num <;>ring
      · norm_num <;>ring
    · simpa [kOne,localMetric,metric] using R1
    · simp only [kOne,localMetric,metric];norm_num
      convert R2 using 1
      · funext r;norm_num <;>ring
      · norm_num <;>ring
    · simpa [kOne,localMetric,metric] using (hasDerivAt_const (0:ℝ) (0:ℝ))
    · simpa [kOne,localMetric,metric] using (hasDerivAt_const (0:ℝ) (0:ℝ))
  have T0:=bttj.const_mul (z^2*ε^2*br)
  have T1:=(bttj.fun_pow 2).const_mul (z^2*ε^2)
  have T2:=bttj.const_mul (z^2*ε)
  have T:∀j:I,HasDerivAt (fun t=>kOne n z w dn dz br bt dbr dbt btt 0 0 t ε j)
      (if j=0 then z^2*ε^2*btt*br else if j=1 then 2*z^2*ε^2*bt*btt
       else if j=2 then z^2*ε*btt else 0) 0:=by
    intro j;fin_cases j
    · simp only [kOne,localMetric,metric];norm_num
      convert T0 using 1
      · funext r;norm_num <;>ring
      · norm_num <;>ring
    · simp only [kOne,localMetric,metric];norm_num
      convert T1 using 1
      · funext r;norm_num <;>ring
      · norm_num <;>ring
    · simp only [kOne,localMetric,metric];norm_num
      convert T2 using 1
      · funext r;norm_num <;>ring
      · norm_num <;>ring
    · simpa [kOne,localMetric,metric] using (hasDerivAt_const (0:ℝ) (0:ℝ))
    · simpa [kOne,localMetric,metric] using (hasDerivAt_const (0:ℝ) (0:ℝ))

  unfold localD
  simp_rw [(R _).deriv,(T _).deriv]
  fin_cases i <;>fin_cases j <;>norm_num [dK] <;>ring

def komarRaw(n z w dn dz br bt dbt btt ε:ℝ):ℝ:=
  n*z*w^2*∑i:I,∑j:I,inverse n z w (ε*br) (ε*bt) 0 i*
    inverse n z w (ε*br) (ε*bt) 2 j*dK n z dn dz br bt dbt btt ε i j

theorem actual_komar_polynomial(n z w dn dz br bt dbt btt ε:ℝ)(N:n≠0)(Z:z≠0):
    komarRaw n z w dn dz br bt dbt btt ε=
     n*z*w^2*ε*(dbt+2*(dz/z-dn/n)*bt)+
       n*z*w^2*ε^3*z^2*bt^2*dbt/n^2:=by
  norm_num [komarRaw,inverse,dK,Fin.sum_univ_succ]
  field_simp [N,Z] <;>ring

theorem actual_komar_jet(n z w dn dz br bt dbt btt:ℝ)(N:n≠0)(Z:z≠0):
    HasDerivAt (komarRaw n z w dn dz br bt dbt btt)
       (n*z*w^2*(dbt+2*(dz/z-dn/n)*bt)) 0:=by
  have J:=(((hasDerivAt_id (0:ℝ)).const_mul (n*z*w^2*(dbt+2*(dz/z-dn/n)*bt))).fun_add
    ((((hasDerivAt_id (0:ℝ)).fun_pow 3).const_mul (n*z*w^2*z^2*bt^2*dbt/n^2))))
  convert J using 1
  · funext e;rw [actual_komar_polynomial n z w dn dz br bt dbt btt e N Z];simp [id_eq];ring
  · norm_num

theorem Wronskian_is_komar {m:Warp}{φ H Hd:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)
    (br btt:ℝ):
    deriv (komarRaw (m.n r) (m.z r) (m.w r) (deriv m.n r) (deriv m.z r) br (H r) (Hd r) btt) 0=
      heatCurrent m H Hd r:=by
  obtain ⟨N,Z,W⟩:=reg.positive r rp
  rw [(actual_komar_jet _ _ _ _ _ br _ _ btt N.ne' Z.ne').deriv]
  unfold heatCurrent redshift K Kpoint sourceFlux heat
  field_simp [N.ne',Z.ne'] <;>ring

#print axioms actual_dK
#print axioms actual_komar_jet
#print axioms Wronskian_is_komar
end AdS5CFT4.Gauge.AxionHeat
