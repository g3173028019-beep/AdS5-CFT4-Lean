import AdS5CFT4.Gauge.RindlerEnergyCoherent
/-! The actual AdS5 BF-saturating 20' scalar is not covered by the
pointwise bare-mass-positive Hamiltonian. In the ball wedge the radial
weight r^3 F and ground transform r^{-2} exactly supply +4/L². Keep
the actual radial boundary work; only the compact-support integral
may drop it. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler.Energy
open Real Filter Set AdS5CFT4.Gauge.Rindler
open scoped Topology

def bfMass(L M2:ℝ):ℝ:=M2+4/L^2
def radialGround(r:ℝ):ℝ:=r⁻¹^2
def radialP(L r:ℝ):ℝ:=r^3*lapse L r

theorem ground_deriv {r:ℝ}(rp:0<r):HasDerivAt radialGround (-2/r^3) r:=by
  apply (((hasDerivAt_id' r).inv rp.ne').pow 2).congr_deriv
  simp only [Pi.inv_apply,id_eq]
  field_simp [rp.ne'] <;> simp [rp.ne']

theorem ground_momentum {L r:ℝ}(rp:0<r):
    radialP L r*deriv radialGround r= -2*lapse L r:=by
  rw [(ground_deriv rp).deriv,radialP]
  field_simp [rp.ne']

theorem actual_ground_BF {L r:ℝ}(lp:0<L)(rp:0<r):
    -(deriv (fun r=>radialP L r*deriv radialGround r) r)/radialGround r=4*r^3/L^2:=by
  have P:(fun s=>radialP L s*deriv radialGround s)=ᶠ[𝓝 r](fun s=>-2*lapse L s):=by
    filter_upwards [Ioi_mem_nhds rp] with s hs
    exact ground_momentum hs
  rw [P.deriv_eq]
  have D:HasDerivAt (fun s:ℝ=>-2*lapse L s) (-4*r/L^2) r:=by
    unfold lapse
    apply ((((hasDerivAt_pow 2 r).sub_const (L^2)).div_const (L^2)).const_mul (-2)).congr_deriv
    ring
  rw [D.deriv,radialGround]
  field_simp [rp.ne',lp.ne'] <;>ring

def improvedEnergy(L M2:ℝ)(F:World→ℝ)(q:World):ℝ:=
  (A L q*(p F q 0)^2+B L q 0*(p F q 1+2*F q/(q 1))^2+
    (∑i:Fin 3,B L q i.succ*(p F q i.succ.succ)^2)+mu (bfMass L M2) q*(F q)^2)/2

def bfCoeff(L:ℝ)(q:World):ℝ:= -2*(q 1)^2*lapse L (q 1)*(Real.exp (q 2))^2
def bfBoundary(L:ℝ)(F:World→ℝ)(i:Spatial)(q:World):ℝ:=
  if i=0 then bfCoeff L q*(F q)^2 else 0

theorem bf_coeff_diff (L:ℝ)(q:World):DifferentiableAt ℝ (bfCoeff L) q:=by
  unfold bfCoeff lapse;fun_prop

theorem bf_boundary_diff {q:World}(L:ℝ)(F:World→ℝ)(i:Spatial)(H:DifferentiableAt ℝ F q):
    DifferentiableAt ℝ (bfBoundary L F i) q:=by
  by_cases Z:i=0
  · have E:bfBoundary L F i=(fun q=>bfCoeff L q*(F q)^2):=by funext q;simp [bfBoundary,Z]
    rw [E]
    exact (bf_coeff_diff L q).mul (H.pow 2)
  · have E:bfBoundary L F i=(fun _=>0):=by funext q;simp [bfBoundary,Z]
    rw [E];exact differentiableAt_const _

theorem actual_coeff_radial (L:ℝ)(q:World):
    p (bfCoeff L) q 1=(-4*q 1*lapse L (q 1)-4*(q 1)^3/L^2)*(Real.exp (q 2))^2:=by
  have R:∀u:ℝ,shift q 1 u 1=q 1+u:=by intro u;simp [shift,basis]
  have S:∀u:ℝ,shift q 1 u 2=q 2:=by intro u;simp [shift,basis]
  have D:HasDerivAt (fun u:ℝ=>q 1+u) 1 0:=(hasDerivAt_id' 0).const_add _
  have K:HasDerivAt (fun u:ℝ=>lapse L (q 1+u)) (2*q 1/L^2) 0:=by
    unfold lapse
    apply (((D.pow 2).sub_const (L^2)).div_const (L^2)).congr_deriv
    simp
  have U:=(((D.pow 2).fun_mul K).const_mul (-2)).mul_const ((exp (q 2))^2)
  have C:HasDerivAt (fun u=>bfCoeff L (shift q 1 u))
      ((-4*q 1*lapse L (q 1)-4*(q 1)^3/L^2)*(Real.exp (q 2))^2) 0:=by
    unfold bfCoeff
    simp_rw [R,S]
    convert U using 1
    · funext u;simp only [Pi.pow_apply];ring
    · simp only [Pi.pow_apply,Nat.cast_ofNat,add_zero,Nat.reduceSub,pow_one,mul_one]
      ring
  exact (actual_partial (bf_coeff_diff L q) 1).unique C

theorem bf_work_radial {q:World}(L:ℝ)(F:World→ℝ)(H:DifferentiableAt ℝ F q):
    p (bfBoundary L F 0) q 1=
      p (bfCoeff L) q 1*(F q)^2+bfCoeff L q*(2*F q*p F q 1):=by
  have D:p (fun x=>F x^2) q 1=2*F q*p F q 1:=by
    rw [show (fun x=>F x^2)=(fun x=>F x*F x) by funext x;ring]
    rw [partial_product H H]
    ring
  have J:DifferentiableAt ℝ (fun x=>F x^2) q:=by
    rw [show (fun x=>F x^2)=(fun x=>F x*F x) by funext x;ring]
    exact H.fun_mul H
  change p (fun q=>bfCoeff L q*(F q)^2) q 1= _
  rw [partial_product (bf_coeff_diff L q) J,D]

theorem actual_BF_ground_transform {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)
    (H:DifferentiableAt ℝ F q):
    2*energyAt L M2 F q=2*improvedEnergy L M2 F q+
      (∑i:Spatial,p (bfBoundary L F i) q i.succ):=by
  have r:=lp.trans rp
  have S:(∑i:Spatial,p (bfBoundary L F i) q i.succ)=p (bfBoundary L F 0) q 1:=by
    rw [Fin.sum_univ_succ]
    have Z(i:Fin 3):p (bfBoundary L F i.succ) q i.succ.succ=0:=by
      have E:bfBoundary L F i.succ=(fun _=>0):=by funext q;simp [bfBoundary,Fin.succ_ne_zero]
      rw [E];simp [p]
    simp_rw [Z]
    simp
  rw [S,bf_work_radial L F H,actual_coeff_radial]
  unfold energyAt energy improvedEnergy bfCoeff bfMass
  rw [Fin.sum_univ_succ]
  unfold B w mu volumeDensity inverseDiag
  norm_num [Matrix.cons_val_succ,Matrix.cons_val_zero]
  field_simp [r.ne',lp.ne'] <;> ring

theorem improved_nonnegative {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(Bf:0≤bfMass L M2)
    (F:World→ℝ):0 ≤ improvedEnergy L M2 F q:=by
  obtain ⟨A0,B0⟩:=positive_coefficients lp rp
  have S:0≤∑i:Fin 3,B L q i.succ*(p F q i.succ.succ)^2:=
    Finset.sum_nonneg (fun i _=>mul_nonneg (B0 i.succ).le (sq_nonneg _))
  have M:0≤mu (bfMass L M2) q:=by unfold mu volumeDensity;have:=lp.trans rp;positivity
  have R:=B0 0
  unfold improvedEnergy;positivity

#print axioms actual_ground_BF
#print axioms actual_BF_ground_transform
#print axioms improved_nonnegative
end AdS5CFT4.Gauge.Rindler.Energy
