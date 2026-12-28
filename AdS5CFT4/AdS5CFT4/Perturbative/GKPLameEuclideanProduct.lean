import AdS5CFT4.Perturbative.GKPLameModes

/-! Exact positive squared-eigenfunction for the actual one-gap transverse
Lamé operator of the finite-spin folded GKP string. For every Euclidean
spectral parameter e≤0 use R=1+k²-e-k² sn²; its actual differential
invariant is the original cubic spectral polynomial. No Bloch spectrum
or determinant is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set

def euProduct(p:Modulus)(e x:ℝ):ℝ:=1+p.k^2-e-p.k^2*sn p x^2
def euSlope(p:Modulus)(x:ℝ):ℝ:= -2*p.k^2*sn p x*cn p x*dn p x
def euAccel(p:Modulus)(x:ℝ):ℝ:= -2*p.k^2*((cn p x*dn p x)^2+
    (potential p x-(1+p.k^2))*sn p x^2)
def euCubic(p:Modulus)(e:ℝ):ℝ:=(p.k^2-e)*(1-e)*(1+p.k^2-e)

theorem euProduct_lower(p:Modulus)(e x:ℝ):1-e≤euProduct p e x:=by
  have A:sn p x^2≤1:=by nlinarith [sn_cn_sq p x,sq_nonneg (cn p x)]
  unfold euProduct
  nlinarith [mul_le_mul_of_nonneg_left A (sq_nonneg p.k)]

theorem euProduct_pos(p:Modulus){e:ℝ}(E:e≤0)(x:ℝ):0<euProduct p e x:=by
  linarith [euProduct_lower p e x]

theorem euCubic_pos(p:Modulus){e:ℝ}(E:e≤0):0<euCubic p e:=by
  unfold euCubic
  have K:0<p.k^2:=sq_pos_of_pos p.pos
  exact mul_pos (mul_pos (sub_pos.mpr (E.trans_lt K)) (by linarith)) (by linarith)

theorem euProduct_jet(p:Modulus)(e x:ℝ):HasDerivAt (euProduct p e) (euSlope p x) x:=by
  unfold euProduct euSlope
  convert (hasDerivAt_const x (1+p.k^2-e)).sub (((sn_jet p x).pow 2).const_mul (p.k^2)) using 1
  ring

theorem euSlope_jet(p:Modulus)(x:ℝ):HasDerivAt (euSlope p) (euAccel p x) x:=by
  have E:euSlope p=fun x=> -2*p.k^2*sn p x*deriv (sn p) x:=by
    funext x
    rw [(sn_jet p x).deriv]
    unfold euSlope
    ring
  rw [E]
  convert (((sn_jet p x).const_mul (-2*p.k^2)).mul (sn_second p x)) using 1
  rw [(sn_jet p x).deriv]
  unfold euAccel
  ring

theorem euProduct_period(p:Modulus)(e x:ℝ):euProduct p e (x+halfPeriod p)=euProduct p e x:=by
  unfold euProduct
  rw [sn_antiperiod,neg_sq]
theorem euSlope_period(p:Modulus)(x:ℝ):euSlope p (x+halfPeriod p)=euSlope p x:=by
  unfold euSlope
  rw [sn_antiperiod,cn_antiperiod,dn_period]
  ring

theorem euProduct_invariant(p:Modulus)(e x:ℝ):
    euSlope p x^2-2*euProduct p e x*euAccel p x+
      4*(potential p x-e)*euProduct p e x^2=4*euCubic p e:=by
  have C:cn p x^2=1-sn p x^2:=by linarith [sn_cn_sq p x]
  have D:dn p x^2=1-p.k^2*sn p x^2:=by linarith [dn_sq p x]
  unfold euSlope euProduct euAccel euCubic potential
  simp only [mul_pow,C,D]
  ring

#print axioms euProduct_jet
#print axioms euSlope_jet
#print axioms euProduct_invariant
end AdS5CFT4.Perturbative.GKP.Lame
