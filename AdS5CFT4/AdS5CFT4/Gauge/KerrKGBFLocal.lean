import AdS5CFT4.Gauge.KerrKGStressEnergy
/-! Ground-state completion of the true equal-spin Kerr radial energy
at the AdS5 BF bound. Unlike the mass-positive Hawking-Reall theorem,
the bare negative mass term is not pointwise positive. The literal
radial integration-by-parts boundary term is retained; the additional
positive term comes from the actual Kerr lapse derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrKGEnergy
open Real
open AdS5CFT4.Moduli.EqualSpin
open scoped BigOperators
def B(u w:ℝ):ℝ:=mass u w*(1-(spin u w)^2)
def fD(u w x:ℝ):ℝ:=1+B u w/x^2-2*fiberC u w/x^3
def surplus(u w x:ℝ):ℝ:=x*fD u w x-x

theorem true_lapse_jet (u w:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (lapse u w) (fD u w x) x:=by
  have J:HasDerivAt (fun t:ℝ=>1/t) (-1/x^2) x:=by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx.ne')
  have H:HasDerivAt (fun t:ℝ=>1/t^2) (-2/x^3) x:=by
    convert (J.pow 2) using 1
    · funext t;simp only [Pi.pow_apply];ring
    · field_simp [hx.ne'] <;>ring <;>simp [mul_inv_cancel₀ hx.ne']
  have D:=(((hasDerivAt_id' x).const_add 1).sub (J.const_mul (B u w))).add
    (H.const_mul (fiberC u w))
  convert D using 1
  · funext t;unfold lapse B;simp only [Pi.add_apply,Pi.sub_apply];ring
  · unfold fD;ring

theorem actual_C_bound {u w:ℝ}(up:0<u)(d:0<nonext u w)(hw:w^2≤1):fiberC u w≤u^3:=by
  rw [fiber_exact up]
  apply (div_le_iff₀ (cap_positive d)).mpr
  unfold cap
  have H:=mul_nonneg (pow_nonneg up.le 3) (sub_nonneg.mpr hw)
  have J:=mul_nonneg (pow_nonneg up.le 4) (sub_nonneg.mpr hw)
  nlinarith

theorem actual_surplus {u w x:ℝ}(up:0<u)(d:0<nonext u w)(hw:w^2≤1)(hx:u<x):
    0<surplus u w x:=by
  have xp:=lt_trans up hx
  have hp:0<B u w:=mul_pos (mass_positive up d) (sub_pos.mpr (spin_subAdS up d))
  have C:=actual_C_bound up d hw
  have H:B u w*u-2*fiberC u w=u^3+u^2-fiberC u w:=by
    unfold B;rw [horizon_mass_identity up d]
    field_simp [up.ne'];ring
  have P:0<B u w*x-2*fiberC u w:=by
    nlinarith [mul_pos hp (sub_pos.mpr hx),sq_pos_of_pos up]
  have Q:surplus u w x=(B u w*x-2*fiberC u w)/x^2:=by
    unfold surplus fD;field_simp [xp.ne'];ring
  rw [Q];exact div_pos P (sq_pos_of_pos xp)

def work(u w:ℝ)(φ:ℝ→ℝ)(x:ℝ):ℝ:=x*lapse u w x*(φ x)^2
def workD(u w:ℝ)(φ:ℝ→ℝ)(x:ℝ):ℝ:=
    (lapse u w x+x*fD u w x)*(φ x)^2+2*x*lapse u w x*φ x*deriv φ x

theorem actual_work_jet (u w:ℝ){x:ℝ}(xp:0<x)(φ:ℝ→ℝ)(hf:DifferentiableAt ℝ φ x):
    HasDerivAt (work u w φ) (workD u w φ x) x:=by
  have H:=(((hasDerivAt_id' x).fun_mul (true_lapse_jet u w xp)).fun_mul (hf.hasDerivAt.pow 2))
  convert H using 1
  · funext t;rfl
  · unfold workD
    simp only [Pi.pow_apply]
    ring

def improved(L u w x m φ:ℝ)(p:Covector):ℝ:=
    L^2*(x^2*lapse u w x*(p 1+φ/x)^2+surplus u w x*φ^2)+
    volumeDensity L x/2*((corot L w p)^2/N2 u w x+
        (fiber L u w x-(delta L u w x)^2/N2 u w x)*(p 2)^2+
        horiz L x p+(m+4/L^2)*φ^2)

theorem true_BF_local {L u w x m:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (φ:ℝ→ℝ)(p:Covector)(hp:p 1=deriv φ x):
    Kenergy L u w x m (φ x) p+L^2*workD u w φ x=improved L u w x m (φ x) p:=by
  rw [true_energy hl up d hx]
  unfold improved workD radial surplus volumeDensity
  rw [←hp]
  field_simp [hl.ne',(lt_trans up hx).ne'] <;>ring

theorem improved_nonnegative {L u w x m:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (hw:w^2≤1)(hm:0≤m+4/L^2)(φ:ℝ)(p:Covector):
    0 ≤ improved L u w x m φ p:=by
  have hx0:=lt_trans up hx
  have hf:=exterior_positive up d hx
  have hh:=squashing_positive up d (x:=x)
  have hN:0<N2 u w x:=div_pos hf hh
  have s:=actual_surplus up d hw hx
  have j:=actual_positive_fiber hl up d hx hw
  have q0:0≤(fiber L u w x-(delta L u w x)^2/N2 u w x)*(p 2)^2:=mul_nonneg j.le (sq_nonneg _)
  have q1:0≤(corot L w p)^2/N2 u w x:=div_nonneg (sq_nonneg _) hN.le
  have q2:0≤horiz L x p:=by unfold horiz;positivity
  unfold improved
  have V:0≤volumeDensity L x/2:=by unfold volumeDensity;positivity
  exact add_nonneg (by positivity) (mul_nonneg V (add_nonneg (add_nonneg (add_nonneg q1 q0) q2) (mul_nonneg hm (sq_nonneg _))))

#print axioms true_lapse_jet
#print axioms actual_surplus
#print axioms actual_work_jet
#print axioms true_BF_local
#print axioms improved_nonnegative
end AdS5CFT4.Gauge.KerrKGEnergy
