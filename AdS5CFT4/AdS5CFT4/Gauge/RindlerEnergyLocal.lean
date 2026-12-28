import AdS5CFT4.Gauge.RindlerEnergyAction
/-! True coordinate differentiation of the real KG energy on the
stationary AdS5 ball wedge. An actual differentiable field and
differentiable first partials are required. Clairaut symmetry is an
explicit regularity premise (e.g. smooth classical fields); not
arbitrary independent point jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler.Energy
open AdS5CFT4.Gauge.Rindler Real Filter Set
open scoped Topology
abbrev World:=Idx→ℝ
def basis(i:Idx):World:=Pi.single i 1
def shift(q:World)(i:Idx)(u:ℝ):World:=q+u • basis i
def p(F:World→ℝ)(q:World)(i:Idx):ℝ:=fderiv ℝ F q (basis i)
def d(F:World→ℝ)(i:Idx)(q:World):ℝ:=p F q i

theorem shift0(q:World)(i:Idx):shift q i 0=q:=by simp [shift]
theorem shift_jet(q:World)(i:Idx):HasDerivAt (shift q i) (basis i) 0:=by
  unfold shift
  simpa using (hasDerivAt_const (0:ℝ) q).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const (basis i))
theorem actual_partial {F:World→ℝ}{q:World}(H:DifferentiableAt ℝ F q)(i:Idx):
    HasDerivAt (fun u=>F (shift q i u)) (p F q i) 0:=
  H.hasFDerivAt.comp_hasDerivAt_of_eq 0 (shift_jet q i) (shift0 q i).symm

theorem partial_product {f g:World→ℝ}{q:World}(F:DifferentiableAt ℝ f q)
    (G:DifferentiableAt ℝ g q)(i:Idx):
    p (fun q=>f q*g q) q i=p f q i*g q+f q*p g q i:=by
  have A:HasDerivAt (fun u=>f (shift q i u)*g (shift q i u)) (p f q i*g q+f q*p g q i) 0:=by
    convert (actual_partial F i).fun_mul (actual_partial G i) using 1 <;>rw [shift0]
  exact (actual_partial (F.mul G) i).unique A

theorem w_diff {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(i:Idx):
    DifferentiableAt ℝ (fun q=>w L q i) q:=by
  have r:=lp.trans rp
  have F:=lapse_pos lp rp
  have delta:=radicand_pos lp rp
  fin_cases i <;>norm_num [w,volumeDensity,inverseDiag,lapse] <;>
    fun_prop (disch:=first | exact delta.ne' | positivity)

theorem A_diff {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1):DifferentiableAt ℝ (A L) q:=
  (w_diff lp rp 0).neg
theorem B_diff {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(i:Spatial):DifferentiableAt ℝ (fun q=>B L q i) q:=
  w_diff lp rp i.succ

theorem static_w(L:ℝ)(q:World)(u:ℝ)(i:Idx):w L (shift q 0 u) i=w L q i:=by
  have R:shift q 0 u 1=q 1:=by simp [shift,basis,Pi.single_apply]
  have S:shift q 0 u 2=q 2:=by simp [shift,basis,Pi.single_apply]
  simp [w,R,S]

theorem static_mu(M2:ℝ)(q:World)(u:ℝ):mu M2 (shift q 0 u)=mu M2 q:=by
  have R:shift q 0 u 1=q 1:=by simp [shift,basis,Pi.single_apply]
  have S:shift q 0 u 2=q 2:=by simp [shift,basis,Pi.single_apply]
  simp [mu,R,S]

structure SmoothAt (F:World→ℝ)(q:World) : Prop where
  diff : DifferentiableAt ℝ F q
  gradientDiff : ∀i:Idx,DifferentiableAt ℝ (d F i) q
  symmetric : ∀i j:Idx,p (d F i) q j=p (d F j) q i

def energyAt(L M2:ℝ)(F:World→ℝ)(q:World):ℝ:=energy L M2 q (F q) (p F q)
def rawFlux(L:ℝ)(F:World→ℝ)(i:Idx)(q:World):ℝ:=
  sqrt (-(metric L (q 1) (q 2)).det)*(∑j:Idx,inverse L (q 1) (q 2) i j*p F q j)
def rawWave(L M2:ℝ)(F:World→ℝ)(q:World):ℝ:=
  ∑i:Idx,p (rawFlux L F i) q i - sqrt (-(metric L (q 1) (q 2)).det)*M2*F q

theorem true_flux {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(i:Idx):
    rawFlux L F i q=w L q i*p F q i:=by
  unfold rawFlux w
  rw [true_volume lp rp]
  simp [inverse,Matrix.diagonal_apply,ite_mul,Finset.sum_ite_eq',mul_assoc]

theorem flux_germ {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(i:Idx):
    rawFlux L F i =ᶠ[𝓝 q] (fun x=>w L x i*p F x i):=by
  have P:Continuous (fun x:World=>x 1):=continuous_apply 1
  have E:∀ᶠ x in 𝓝 q,L<x 1:=P.continuousAt.preimage_mem_nhds (Ioi_mem_nhds rp)
  filter_upwards [E] with x hx
  exact true_flux lp hx F i

def spatialMomentum(L:ℝ)(F:World→ℝ)(i:Spatial)(q:World):ℝ:=B L q i*p F q i.succ
def wave(L M2:ℝ)(F:World→ℝ)(q:World):ℝ:=
  -A L q*p (d F 0) q 0+(∑i:Spatial,p (spatialMomentum L F i) q i.succ)-mu M2 q*F q

theorem original_wave {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q):
    rawWave L M2 F q=wave L M2 F q:=by
  unfold rawWave wave
  rw [true_volume lp rp,Fin.sum_univ_succ]
  have E(i:Idx):p (rawFlux L F i) q i=p (fun x=>w L x i*p F x i) q i:=by
    unfold p;rw [(flux_germ lp rp F i).fderiv_eq];rfl
  simp_rw [E]
  have Z:p (fun x=>w L x 0*p F x 0) q 0= -A L q*p (d F 0) q 0:=by
    have T:=((actual_partial (H.gradientDiff 0) 0).const_mul (w L q 0))
    have K:HasDerivAt (fun u=>w L (shift q 0 u) 0*p F (shift q 0 u) 0) (w L q 0*p (d F 0) q 0) 0:=by
      simpa [static_w,d] using T
    unfold A
    rw [neg_neg]
    exact (actual_partial ((w_diff lp rp 0).mul (H.gradientDiff 0)) 0).unique K
  rw [Z]
  rfl

def energyFlux(L:ℝ)(F:World→ℝ)(i:Spatial)(q:World):ℝ:=
  -spatialMomentum L F i q*p F q 0

theorem local_energy_time {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q):
    HasDerivAt (fun u=>energyAt L M2 F (shift q 0 u))
      (A L q*p F q 0*p (d F 0) q 0+
        (∑i:Spatial,B L q i*p F q i.succ*p (d F i.succ) q 0)+mu M2 q*F q*p F q 0) 0:=by
  have X:=((actual_partial (H.gradientDiff 0) 0).pow 2).const_mul (A L q)
  have Y(i:Spatial):HasDerivAt (fun u=>B L q i*(p F (shift q 0 u) i.succ)^2)
      (2*(B L q i*p F q i.succ*p (d F i.succ) q 0)) 0:=by
    apply (((actual_partial (H.gradientDiff i.succ) 0).pow 2).const_mul (B L q i)).congr_deriv
    rw [shift0];unfold d;ring
  have S:HasDerivAt (fun u=>∑i:Spatial,B L q i*(p F (shift q 0 u) i.succ)^2)
      (∑i:Spatial,2*(B L q i*p F q i.succ*p (d F i.succ) q 0)) 0:=
    HasDerivAt.fun_sum (fun i _=>Y i)
  have Z:=((actual_partial H.diff 0).pow 2).const_mul (mu M2 q)
  unfold energyAt energy A B
  simp_rw [static_w,static_mu]
  apply ((X.fun_add S |>.fun_add Z).div_const 2).congr_deriv
  rw [shift0,←Finset.mul_sum]
  unfold A B d
  ring

theorem local_flux_derivative {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q)(i:Spatial):
    HasDerivAt (fun u=>energyFlux L F i (shift q i.succ u))
      (-(p (spatialMomentum L F i) q i.succ*p F q 0+
        spatialMomentum L F i q*p (d F 0) q i.succ)) 0:=by
  have M:DifferentiableAt ℝ (spatialMomentum L F i) q:=
    (B_diff lp rp i).mul (H.gradientDiff i.succ)
  have X:=((actual_partial M i.succ).fun_mul (actual_partial (H.gradientDiff 0) i.succ)).fun_neg
  simpa [energyFlux,d,shift0] using X

theorem actual_energy_conservation {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q):
    deriv (fun u=>energyAt L M2 F (shift q 0 u)) 0+
      (∑i:Spatial,deriv (fun u=>energyFlux L F i (shift q i.succ u)) 0)=
        -p F q 0*rawWave L M2 F q:=by
  rw [(local_energy_time lp rp F H).deriv,original_wave lp rp F H]
  simp_rw [(local_flux_derivative lp rp F H _).deriv,spatialMomentum,H.symmetric _ 0]
  unfold wave spatialMomentum
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,←Finset.sum_mul]
  ring

#print axioms original_wave
#print axioms actual_energy_conservation
end AdS5CFT4.Gauge.Rindler.Energy
