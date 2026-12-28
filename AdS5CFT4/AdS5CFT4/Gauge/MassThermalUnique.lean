import AdS5CFT4.Gauge.MassThermalRegular
/-! Selected regular horizon solution actually unique. The scalar
Gauss equation's true Wronskian integrating factor is
t(1−t)^(2a), vanishing at t=0. For finite continuous field and
first derivative at the horizon, conservation forces the
Wronskian to zero. The actual Euler branch is positive, so quotient
is constant and its normalized horizon value determines it.
No quasinormal or nonlinear BVP uniqueness is claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology
theorem gauss_positive {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t∈Ioo 0 1):0<gauss a t:=by
  have I:=kernel_integrable ha ha1 ht.2 0
  have B:=betaWeight_integrable ha (sub_pos.mpr ha1)
  have E:∀ᵐu ∂mu,betaWeight a (1-a) u≤kernel a 0 t u:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    have p:=SphereShape.base_pos ht.2.le hu
    have r:1-t*u≤1:=by nlinarith [mul_nonneg ht.1.le hu.1.le]
    have e:1≤(1-t*u)^(-a):=by
      calc
        (1:ℝ)=1^(-a):=(one_rpow _).symm
        _≤_:=rpow_le_rpow_of_nonpos p r (neg_nonpos.mpr ha.le)
    unfold betaWeight kernel
    simp only [Nat.cast_zero,add_zero,show 1-a-1= -a by ring]
    exact le_mul_of_one_le_right (mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg (sub_pos.mpr hu.2).le _)) e
  have H:=integral_mono_ae B I E
  change _ ≤ integralMode a 0 t at H
  rw [betaWeight_eval ha (sub_pos.mpr ha1),show a+(1-a)=1 by ring,Gamma_one,div_one] at H
  unfold gauss
  exact div_pos ((normBeta_pos ha ha1).trans_le H) (normBeta_pos ha ha1)

def integratingFactor(a t:ℝ):ℝ:=t*(1-t)^(2*a)
def factorPrime(a t:ℝ):ℝ:=(1-t)^(2*a)-2*a*t*(1-t)^(2*a-1)
theorem factor_jet(a:ℝ){t:ℝ}(ht:t<1):
    HasDerivAt (integratingFactor a) (factorPrime a t) t:=by
  have h:=((hasDerivAt_rpow_const (p:=2*a) (Or.inl (sub_pos.mpr ht).ne')).comp t
    ((hasDerivAt_id' t).const_sub 1))
  unfold integratingFactor factorPrime
  apply ((hasDerivAt_id' t).mul h).congr_deriv
  simp only [Function.comp_apply];ring

def wron(a:ℝ)(F Fp:ℝ→ℝ)(t:ℝ):ℝ:=F t*gaussPrime a t-Fp t*gauss a t
theorem wron_jet {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t<1)(F Fp:ℝ→ℝ)(Fpp:ℝ)
    (d:HasDerivAt F (Fp t) t)(dd:HasDerivAt Fp Fpp t):
    HasDerivAt (wron a F Fp) (F t*gaussSecond a t-Fpp*gauss a t) t:=by
  unfold wron
  apply ((d.mul (gauss_prime_jet ha ha1 ht)).sub (dd.mul (gauss_jet ha ha1 ht))).congr_deriv
  ring
theorem conserved_wron {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t∈Ioo 0 1)(F Fp:ℝ→ℝ)(Fpp:ℝ)
    (d:HasDerivAt F (Fp t) t)(dd:HasDerivAt Fp Fpp t)
    (e:eulerOp a t (F t) (Fp t) Fpp=0):
    HasDerivAt (fun t=>integratingFactor a t*wron a F Fp t) 0 t:=by
  have r:=actual_gauss_ode ha ha1 ht.2
  apply ((factor_jet a ht.2).mul (wron_jet ha ha1 ht.2 F Fp Fpp d dd)).congr_deriv
  unfold factorPrime integratingFactor wron
  rw [show (1-t)^(2*a-1)=(1-t)^(2*a)/(1-t) by rw [rpow_sub (sub_pos.mpr ht.2),rpow_one]]
  unfold eulerOp at e r
  field_simp [(sub_pos.mpr ht.2).ne']
  linear_combination (1-t)^(2*a)*(F t*r-gauss a t*e)

theorem unique_regular {a:ℝ}(ha:0<a)(ha1:a<1)(F Fp:ℝ→ℝ)
    (d:∀t∈Ioo 0 1,HasDerivAt F (Fp t) t)
    (dd:∀t∈Ioo 0 1,HasDerivAt Fp (deriv Fp t) t)
    (eq:∀t∈Ioo 0 1,eulerOp a t (F t) (Fp t) (deriv Fp t)=0)
    (cF:ContinuousAt F 0)(cFp:ContinuousAt Fp 0)(hF:F 0=1):
    ∀t∈Ioo 0 1,F t=gauss a t:=by
  let W:=fun t=>integratingFactor a t*wron a F Fp t
  have J:∀t∈Ioo 0 1,HasDerivAt W 0 t:=fun t ht=>conserved_wron ha ha1 ht F Fp _ (d t ht) (dd t ht) (eq t ht)
  have C:∀t∈Ioo 0 1,W t=W (1/2):=by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1) isPreconnected_Ioo
      (fun x hx=>(J x hx).differentiableAt.differentiableWithinAt)
      (fun x hx=>(J x hx).deriv) ht (by norm_num)
  have cG:ContinuousAt (gauss a) 0:=(gauss_jet ha ha1 (by norm_num)).continuousAt
  have cGp:ContinuousAt (gaussPrime a) 0:=(gauss_prime_jet ha ha1 (by norm_num)).continuousAt
  have hW:ContinuousAt W 0:=((factor_jet a (by norm_num:0<(1:ℝ))).continuousAt).mul
    ((cF.mul cGp).sub (cFp.mul cG))
  have W0:W 0=0:=by unfold W integratingFactor;ring
  have L:Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [W0] using hW.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:W=ᶠ[𝓝[>] (0:ℝ)](fun _=>W (1/2)):=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with t ht h1
    exact C t ⟨ht,h1⟩
  have Z:W (1/2)=0:=tendsto_nhds_unique (tendsto_const_nhds (x:=W (1/2))) (L.congr' E)
  have G:∀t∈Ioo 0 1,wron a F Fp t=0:=by
    intro t ht
    have K:=C t ht;rw [Z] at K
    have Q:0 < integratingFactor a t:=mul_pos ht.1 (rpow_pos_of_pos (sub_pos.mpr ht.2) _)
    exact (mul_eq_zero.mp K).resolve_left Q.ne'
  let R:=fun t=>F t/gauss a t
  have dR:∀t∈Ioo 0 1,HasDerivAt R 0 t:=by
    intro t ht
    apply ((d t ht).div (gauss_jet ha ha1 ht.2) (gauss_positive ha ha1 ht).ne').congr_deriv
    have K:=G t ht
    unfold wron at K
    rw [show Fp t*gauss a t-F t*gaussPrime a t=0 by linarith,zero_div]
  have C':∀t∈Ioo 0 1,R t=R (1/2):=by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1) isPreconnected_Ioo
      (fun x hx=>(dR x hx).differentiableAt.differentiableWithinAt)
      (fun x hx=>(dR x hx).deriv) ht (by norm_num)
  have g0:=true_regular_H ha ha1
  have R0:R 0=1:=by unfold R;rw [hF,g0,div_one]
  have cR:ContinuousAt R 0:=cF.div cG (by rw [g0];norm_num)
  have L':Tendsto R (𝓝[>] (0:ℝ)) (𝓝 1):=by
    rw [←R0];exact cR.tendsto.mono_left nhdsWithin_le_nhds
  have E':R=ᶠ[𝓝[>] (0:ℝ)](fun _=>R (1/2)):=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with t ht h1
    exact C' t ⟨ht,h1⟩
  have Q:R (1/2)=1:=tendsto_nhds_unique (tendsto_const_nhds (x:=R (1/2))) (L'.congr' E')
  intro t ht
  have K:=C' t ht
  rw [Q] at K
  exact (div_eq_one_iff_eq (gauss_positive ha ha1 ht).ne').mp K
#print axioms conserved_wron
#print axioms unique_regular
end AdS5CFT4.Gauge.MassThermal
