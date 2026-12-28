import AdS5CFT4.Localization.ReplicaBlackHole
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Reconstruction of the bolt-regular radial KG form in the actual
hyperbolic black hole. The trial scalar has r⁻³ falloff, and no BF
boundary source. We do not import an indicial or fitted eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Filter Set MeasureTheory AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology
def field (h b r:ℝ):ℝ:=(sqrt (r^2-h^2+b))⁻¹^3
theorem field_jet {h b r:ℝ}(bp:0<b)(hh:0<h)(hr:h≤r):
    HasDerivAt (field h b) (-(3*r)*field h b r/(r^2-h^2+b)) r:=by
  have a:0<r^2-h^2+b:=by nlinarith [pow_le_pow_left₀ hh.le hr 2]
  have d:=(((hasDerivAt_pow 2 r).sub_const (h^2)).add_const b).sqrt a.ne'
  have k:=(d.inv (sqrt_ne_zero'.mpr a)).pow 3
  apply k.congr_deriv
  simp only [field,Pi.inv_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,one_mul,mul_one,show -h^2+b+r^2=r^2-h^2+b by ring]
  rw [show (√(r^2-h^2+b))^2=r^2-h^2+b from sq_sqrt a.le]
  field_simp [a.ne',(sqrt_ne_zero'.mpr a)] <;>ring
theorem field_sq {h b r:ℝ}(bp:0<b)(hh:0<h)(hr:h≤r):field h b r^2=1/(r^2-h^2+b)^3:=by
  have a:0<r^2-h^2+b:=by nlinarith [pow_le_pow_left₀ hh.le hr 2]
  unfold field;rw [←pow_mul,pow_mul (√(r^2-h^2+b))⁻¹ 2 3,inv_pow,sq_sqrt a.le,inv_pow,one_div]
def density(h b l z:ℝ):ℝ:=
  (9*(z+h^2)*z*(z+2*h^2-1)/(z+b)^5+(l-4*(z+h^2))/(z+b)^3)/2
theorem measured_density {h b z:ℝ}(hh:0<h)(bp:0<b)(zp:0<z)(l:ℝ):
    let r:=sqrt (z+h^2)
    r^3*(f (mass h) r*(deriv (field h b) r)^2+(l/r^2-4)*field h b r^2)/(2*r)=density h b l z:=by
  dsimp only
  let r:=sqrt (z+h^2)
  have rp:0<r:=by dsimp [r];positivity
  have e:r^2=z+h^2:=sq_sqrt (by positivity)
  have hr:h≤r:=by nlinarith [sq_nonneg (r-h)]
  have dg:deriv (field h b) r=-(3*r)*field h b r/(r^2-h^2+b):=(field_jet bp hh hr).deriv
  change r^3*(f (mass h) r*(deriv (field h b) r)^2+(l/r^2-4)*field h b r^2)/(2*r)=_
  rw [dg,div_pow,mul_pow,field_sq bp hh hr]
  unfold f mass density
  rw [show ∀X:ℝ,r^3*X/(2*r)=r^2/2*X from fun X=>by field_simp [rp.ne'] <;>ring]
  simp only [neg_sq,mul_pow,e]
  field_simp [show z+b≠0 by positivity,show z+h^2≠0 by positivity] <;>ring
private theorem ipow {b:ℝ}(bp:0<b)(n:ℕ)(np:0<n):
    IntegrableOn (fun z:ℝ=>1/(z+b)^(n+1)) (Ioi 0) ∧
    (∫z in Ioi (0:ℝ),1/(z+b)^(n+1))=1/((n:ℝ)*b^n):=by
  let P:=fun z:ℝ=>(-1/(n:ℝ))/(z+b)^n
  have D(z:ℝ)(zp:z∈Ici 0):HasDerivAt P (1/(z+b)^(n+1)) z:=by
    have zz:0<z+b:=by linarith [zp.out]
    have nn:(n:ℝ)≠0:=by exact_mod_cast np.ne'
    have y:=((hasDerivAt_id z).add_const b).pow n
    apply ((hasDerivAt_const z (-1/(n:ℝ))).div y (pow_ne_zero _ zz.ne')).congr_deriv
    simp only [id_eq,Pi.pow_apply,mul_one,zero_mul,zero_sub,neg_mul,neg_div,neg_neg]
    have k:(z+b)^n=(z+b)^(n-1)*(z+b):=by rw [←pow_succ,Nat.sub_add_cancel np]
    rw [pow_succ (z+b) n,k]
    field_simp [zz.ne',nn] <;>ring
  have lim:Tendsto P atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop np.ne').comp (tendsto_atTop_add_const_right atTop b tendsto_id))
  have integ:IntegrableOn (fun z:ℝ=>1/(z+b)^(n+1)) (Ioi 0):=integrableOn_Ioi_deriv_of_nonneg' D (fun z hz=>by positivity [hz.out]) lim
  refine ⟨integ,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' D integ lim]
  dsimp [P];ring
private def coeff2:ℝ:=5/2
private def coeff3(h b l:ℝ):ℝ:=(9*(3*h^2-1-3*b)+l-4*h^2+4*b)/2
private def coeff4(h b:ℝ):ℝ:=9*(b^2-b*(2*h^2-1)+(h^2-b)*(2*h^2-1-2*b))/2
private def coeff5(h b:ℝ):ℝ:=9*((h^2-b)*(-b)*(2*h^2-1-b))/2
private theorem density_split {b z:ℝ}(bp:0<b)(zp:0<z)(h l:ℝ):
    density h b l z=coeff2*(1/(z+b)^2)+coeff3 h b l*(1/(z+b)^3)+coeff4 h b*(1/(z+b)^4)+coeff5 h b*(1/(z+b)^5):=by
  unfold density coeff2 coeff3 coeff4 coeff5;field_simp [show z+b≠0 by positivity] <;>ring
theorem measured_radial {b:ℝ}(bp:0<b)(h l:ℝ):
    (∫z in Ioi (0:ℝ),density h b l z)=
      (2*b^2+2*b*(h^2-1/2)+4*b*l-5*b+12*(h^2-1/2)^2+6*(h^2-1/2))/(16*b^3):=by
  have i2:IntegrableOn (fun z=>coeff2*(1/(z+b)^2)) (Ioi 0):=(ipow bp 1 (by decide)).1.const_mul _
  have i3:IntegrableOn (fun z=>coeff3 h b l*(1/(z+b)^3)) (Ioi 0):=(ipow bp 2 (by decide)).1.const_mul _
  have i4:IntegrableOn (fun z=>coeff4 h b*(1/(z+b)^4)) (Ioi 0):=(ipow bp 3 (by decide)).1.const_mul _
  have i5:IntegrableOn (fun z=>coeff5 h b*(1/(z+b)^5)) (Ioi 0):=(ipow bp 4 (by decide)).1.const_mul _
  have i23:IntegrableOn (fun z=>coeff2*(1/(z+b)^2)+coeff3 h b l*(1/(z+b)^3)) (Ioi 0):=i2.add i3
  have i234:IntegrableOn (fun z=>coeff2*(1/(z+b)^2)+coeff3 h b l*(1/(z+b)^3)+coeff4 h b*(1/(z+b)^4)) (Ioi 0):=i23.add i4
  rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>density_split bp hz.out h l),
    integral_add i234 i5,integral_add i23 i4,integral_add i2 i3]
  simp only [integral_const_mul,(ipow bp 1 (by decide)).2,(ipow bp 2 (by decide)).2,(ipow bp 3 (by decide)).2,(ipow bp 4 (by decide)).2]
  norm_num [coeff2,coeff3,coeff4,coeff5];field_simp [bp.ne'] <;>ring
theorem large_q {q:ℝ}(hq:48≤q):0<H q^2-1/2 ∧ H q^2-1/2≤1/128:=by
  have qp:0<q:=by linarith
  have hp:=hpos qp
  have S:=smooth_eq qp
  have n:=nonextreme qp
  have z:H q≤1:=by
    by_contra! h
    have k:H q<2*H q^2-1:=by nlinarith [sq_nonneg (H q-1)]
    have m:=mul_le_mul_of_nonneg_right hq n.le
    nlinarith only [k,m,S,h]
  have hsmall:H q≤3/4:=by
    by_contra! h
    have ss:(3/4:ℝ)^2≤H q^2:=pow_le_pow_left₀ (by norm_num) h.le 2
    have m:=mul_le_mul_of_nonneg_right hq n.le
    linarith only [ss,m,z,S]
  constructor
  · linarith
  · have m:=mul_le_mul_of_nonneg_right hq n.le
    linarith only [m,hsmall,S]
theorem radial_negative {q:ℝ}(hq:48≤q):
    (∫z in Ioi (0:ℝ),density (H q) (1/6) (13/12) z)≤ -591/8192:=by
  rw [measured_radial (by norm_num : 0<(1:ℝ)/6)]
  have e:=large_q hq
  have sqb: (H q^2-(1/2:ℝ))^2 ≤ (1/128:ℝ)^2:=pow_le_pow_left₀ e.1.le e.2 2
  norm_num
  nlinarith only [e.2,sqb]
#print axioms measured_density
#print axioms measured_radial
#print axioms radial_negative
end AdS5CFT4.Moduli.RenyiRebuilt
