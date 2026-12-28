import AdS5CFT4.Moduli.D3ChargedBallGeometry
/-! Two-parameter small-ball area calibration. In addition to the
previous mass primitive P1, the physical positive z⁶ lapse term
requires a genuinely different negative charge primitive P2.
Exact dual-norm cancellation holds jointly in μ and ν, retaining
their mixed second-order defect rather than neglecting the mass
when taking a physical small-ball charge response. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedBall
open HeatBall MeasureTheory Filter Set
open scoped Interval Topology

def P2(r z:ℝ):ℝ:=-S r z*r^5/10+r^7/(14*S r z)
def A2(r z:ℝ):ℝ:=z^3*(2*r^4/(5*S r z)-S r z*r^2/2-r^6/(14*(S r z)^3))
def B2(r z:ℝ):ℝ:=-z^4*(r^3/(10*S r z)+r^5/(14*(S r z)^3))
def jet2(r z d:ℝ):ℝ:=W r z*(A2 r z+B2 r z*d)
theorem P2_graph_derivative {z:ℝ→ℝ}{r d:ℝ}(hz:0<z r)(hd:HasDerivAt z d r):
    HasDerivAt (fun t=>P2 t (z t)) (jet2 r (z r) d) r:=by
  have hs:=Spos r hz
  have dS:=slopeS hz hd
  have a:=((dS.mul ((hasDerivAt_id r).pow 5)).div_const 10).fun_neg
  have b:=((hasDerivAt_id r).pow 7).div (dS.const_mul 14) (by positivity)
  convert (a.fun_add b) using 1
  · funext t;unfold P2;simp [Pi.pow_apply,id_eq];ring
  · unfold jet2 A2 B2 W
    simp only [id_eq,Pi.pow_apply]
    field_simp [hs.ne',hz.ne'] <;>ring
theorem P2_dual_cancel(r:ℝ){z:ℝ}(hz:0<z):
    2*(A r z*A2 r z+B r z*B2 r z)= -z^6*(B r z)^2:=by
  have h:=Spos r hz
  unfold A B A2 B2
  field_simp [h.ne']
  linear_combination -(700*r^2*(S r z)^2)*(Ssq r z)

def sizeA(r z:ℝ):ℝ:=|A1 r z|+|A2 r z|
def sizeB(r z:ℝ):ℝ:=|B1 r z|+|B2 r z|
def sizeF(z:ℝ):ℝ:=z^4+z^6
def err(r z:ℝ):ℝ:=(sizeA r z)^2+(sizeB r z)^2+
    2*sizeF z*sizeB r z+sizeF z*(sizeB r z)^2

theorem two_weight_bound {μ ν:ℝ}(m:0≤μ)(n:0≤ν)(a b:ℝ):
    |μ*a+ν*b|≤(μ+ν)*(|a|+|b|):=by
  calc
    _≤|μ*a|+|ν*b|:=abs_add_le _ _
    _=μ*|a|+ν*|b|:=by rw [abs_mul,abs_mul,abs_of_nonneg m,abs_of_nonneg n]
    _≤_:=by nlinarith [mul_nonneg m (abs_nonneg b),mul_nonneg n (abs_nonneg a)]

/-- Genuine dual norm cancellation with all mixed terms kept.
The displayed defect bound applies to μ,ν nonnegative and μ+ν≤1. -/
theorem dual_error(r:ℝ){z μ ν C:ℝ}(zp:0<z)(m:0≤μ)(n:0≤ν)(small:μ+ν≤1)(hC:err r z≤C):
    (A r z+μ*A1 r z+ν*A2 r z)^2+
      F μ ν z*(B r z+μ*B1 r z+ν*B2 r z)^2≤1+C*(μ+ν)^2:=by
  let t:=μ+ν
  let U:=μ*A1 r z+ν*A2 r z
  let V:=μ*B1 r z+ν*B2 r z
  let e:=-μ*z^4+ν*z^6
  let a:=sizeA r z
  let b:=sizeB r z
  let c:=sizeF z
  have tp:0≤t:=add_nonneg m n
  have ap:0≤a:=by unfold a sizeA;positivity
  have bp:0≤b:=by unfold b sizeB;positivity
  have cp:0≤c:=by unfold c sizeF;positivity
  have hu:|U|≤t*a:=two_weight_bound m n _ _
  have hv:|V|≤t*b:=two_weight_bound m n _ _
  have he:|e|≤t*c:=by
    have h:=two_weight_bound m n (-(z^4)) (z^6)
    simpa [e,t,c,sizeF,abs_of_nonneg (pow_nonneg zp.le 4),abs_of_nonneg (pow_nonneg zp.le 6),neg_mul,mul_neg] using h
  obtain ⟨h0,h1⟩:=HeatBall.dual_cancel r zp
  have h2:=P2_dual_cancel r zp
  have hb:|B r z|≤1:=by
    have hh:(B r z)^2≤(1:ℝ)^2:=by nlinarith [sq_nonneg (A r z)]
    simpa using (sq_le_sq).mp hh
  have U2:U^2≤(t*a)^2:=(sq_le_sq).mpr (by simpa [abs_of_nonneg (mul_nonneg tp ap)] using hu)
  have V2:V^2≤(t*b)^2:=(sq_le_sq).mpr (by simpa [abs_of_nonneg (mul_nonneg tp bp)] using hv)
  have cross:e*B r z*V≤t^2*c*b:=by
    calc
      _≤|e * B r z * V|:=le_abs_self _
      _=|e| * |B r z| * |V|:=by simp [abs_mul]
      _≤(t*c)*1*(t*b):=by gcongr
      _=_:=by ring
  have cubic:e*V^2≤t^2*c*b^2:=by
    calc
      _≤|e| * V^2:=mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg V)
      _≤(t*c)*(t*b)^2:=by gcongr
      _=t*(t^2*c*b^2):=by ring
      _≤1*(t^2*c*b^2):=mul_le_mul_of_nonneg_right small (by positivity)
      _=_:=by ring
  have lin:2*(A r z*U+B r z*V)+e*(B r z)^2=0:=by
    unfold U V e
    linear_combination μ*h1+ν*h2
  have eq:(A r z+U)^2+(1+e)*(B r z+V)^2=
      1+U^2+V^2+2*(e*B r z*V)+e*V^2:=by linear_combination h0+lin
  change (A r z+μ*A1 r z+ν*A2 r z)^2+
    (1-μ*z^4+ν*z^6)*(B r z+μ*B1 r z+ν*B2 r z)^2≤1+C*t^2
  rw [show A r z+μ*A1 r z+ν*A2 r z=A r z+U by unfold U;ring,
    show B r z+μ*B1 r z+ν*B2 r z=B r z+V by unfold V;ring,
    show 1-μ*z^4+ν*z^6=1+e by unfold e;ring,eq]
  have hc:a^2+b^2+2*c*b+c*b^2≤C:=hC
  have er:=mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  nlinarith only [U2,V2,cross,cubic,er]

theorem pointwise_calibration(r d:ℝ){z μ ν C:ℝ}(zp:0<z)(m:0≤μ)(n:0≤ν)(small:μ+ν≤1)
    (Cp:0≤C)(hp:0<F μ ν z)(he:err r z≤C):
    calibrationDensity r z d+μ*jet1 r z d+ν*jet2 r z d≤(1+C*(μ+ν)^2)*density μ ν r z d:=by
  have h:=covector_bound (d:=d) hp (le_add_of_nonneg_right (mul_nonneg Cp (sq_nonneg (μ+ν))))
    (dual_error r zp m n small he)
  have wp:0≤W r z:=by unfold W;positivity
  rw [cal0_normalized _ _ zp,density,jet1,jet2]
  linarith only [mul_le_mul_of_nonneg_left h wp]

#print axioms P2_graph_derivative
#print axioms P2_dual_cancel
#print axioms pointwise_calibration
end AdS5CFT4.Moduli.ChargedBall
