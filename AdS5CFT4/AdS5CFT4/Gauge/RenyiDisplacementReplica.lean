import AdS5CFT4.Gauge.RenyiDisplacementTaylor
import AdS5CFT4.Gauge.RenyiDisplacementCoordinate
/-! Actual Taylor coefficients of the bolt radius and exact
Frobenius exponent, derived from the independently smooth
hyperbolic replica relation. The power n/2 is not fitted to
the desired boundary response. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Real Filter Set AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology
namespace Jet2
theorem reciprocal {f:ℝ→ℝ}{a b c:ℝ}(F:Jet2 f a b c)(ha:a≠0):
    Jet2 (fun x=>(f x)⁻¹) a⁻¹ (-b/a^2) (b^2/a^3-c/a^2):=by
  have p:f 0≠0:=by rw [F.value];exact ha
  have H:=F.first.inv p
  have Hn:∀ᶠ x:ℝ in 𝓝 0,f x≠0:=
    F.first.continuousAt.eventually (isOpen_ne.mem_nhds p)
  refine ⟨by rw [F.value],?_,?_,?_⟩
  · convert H using 1
    rw [F.value] <;>ring
  · have V:=((F.second.neg).div (F.first.pow 2) (pow_ne_zero _ p))
    have E:HasDerivAt (fun x=> -deriv f x/(f x)^2) (2*(b^2/a^3-c/a^2)) 0:=by
      apply V.congr_deriv
      simp only [Pi.pow_apply,Pi.neg_apply,F.first.deriv,F.value]
      field_simp [ha]
      ring
    apply E.congr_of_eventuallyEq
    filter_upwards [F.regular,Hn] with x hx hp
    convert (hx.hasDerivAt.inv hp).deriv using 1 <;>ring
  · filter_upwards [F.regular,Hn] with x hx hp
    exact hx.inv hp
theorem squareRoot {f:ℝ→ℝ}{a b c:ℝ}(F:Jet2 f a b c)(ha:0<a):
    Jet2 (fun x=>sqrt (f x)) (sqrt a) (b/(2*sqrt a))
      (c/(2*sqrt a)-b^2/(8*(sqrt a)^3)):=by
  have p:0<f 0:=by rw [F.value];exact ha
  have H:=F.first.sqrt p.ne'
  have Hp:∀ᶠ x:ℝ in 𝓝 0,0<f x:=F.first.continuousAt.eventually (Ioi_mem_nhds p)
  refine ⟨by rw [F.value],?_,?_,?_⟩
  · convert H using 1
    rw [F.value]
  · have V:=F.second.div (H.const_mul 2) (by positivity : 2*sqrt (f 0)≠0)
    have E:HasDerivAt (fun x=>deriv f x/(2*sqrt (f x)))
      (2*(c/(2*sqrt a)-b^2/(8*(sqrt a)^3))) 0:=by
      apply V.congr_deriv
      rw [F.first.deriv,F.value]
      field_simp [(sqrt_pos.mpr ha).ne']
      ring
    apply E.congr_of_eventuallyEq
    filter_upwards [F.regular,Hp] with x hx hp
    exact (hx.hasDerivAt.sqrt hp.ne').deriv
  · filter_upwards [F.regular,Hp] with x hx hp
    exact hx.sqrt hp.ne'
end Jet2

def exponent(δ:ℝ):ℝ:=sqrt (1+δ)/(2*(1+2*δ))
theorem actual_exponent_jet:Jet2 exponent (1/2) (-3/4) (23/16):=by
  have A:Jet2 (fun δ:ℝ=>1+δ) 1 1 0:=by
    convert Jet2.polynomial 1 1 0 using 1 <;>funext x <;>ring
  have B:Jet2 (fun δ:ℝ=>1+2*δ) 1 2 0:=by
    convert Jet2.polynomial 1 2 0 using 1 <;>funext x <;>ring
  have C:=((A.squareRoot (by norm_num)).mul (B.reciprocal (by norm_num))).smul (1/2)
  convert C using 1
  · funext δ;unfold exponent;rw [div_eq_mul_inv,mul_inv_rev];norm_num <;>ring
  all_goals norm_num
theorem physical_exponent {n:ℝ}(hn:0<n):exponent ((H n)^2-1)=n/2:=by
  unfold exponent
  rw [show 1+((H n)^2-1)=(H n)^2 by ring,sqrt_sq (hpos hn).le,
    show 1+2*((H n)^2-1)=2*(H n)^2-1 by ring]
  set A:ℝ:=2*(H n)^2-1
  have P:0<A:=nonextreme hn
  have S:n*A=H n:=smooth_eq hn
  calc
    _=(n*A)/(2*A):=congrArg (fun x:ℝ=>x/(2*A)) S.symm
    _=_:=by field_simp [P.ne']

def replicaRadius(e:ℝ):ℝ:=H (1+e)
def replicaS(e:ℝ):ℝ:=(replicaRadius e)^2
theorem actual_radius_jet:Jet2 replicaRadius 1 (-1/3) (10/27):=by
  have A:Jet2 (fun e:ℝ=>1+8*(1+e)^2) 9 16 8:=by
    convert Jet2.polynomial 9 16 8 using 1 <;>funext x <;>ring
  have B:Jet2 (fun e:ℝ=>4*(1+e)) 4 4 0:=by
    convert Jet2.polynomial 4 4 0 using 1 <;>funext x <;>ring
  have C:=((Jet2.constant 1).add (A.squareRoot (by norm_num))).mul (B.reciprocal (by norm_num))
  have W:√(9:ℝ)=3:=by norm_num
  convert C using 1
  · funext e;unfold replicaRadius H;rw [div_eq_mul_inv]
  all_goals norm_num [W]
theorem actual_s_jet:Jet2 replicaS 1 (-2/3) (23/27):=by
  change Jet2 (fun e=>replicaRadius e^2) 1 (-2/3) (23/27)
  convert actual_radius_jet.sq using 1 <;>norm_num

#print axioms Jet2.reciprocal
#print axioms Jet2.squareRoot
#print axioms actual_exponent_jet
#print axioms actual_s_jet
end AdS5CFT4.Gauge.RenyiDisplacement
