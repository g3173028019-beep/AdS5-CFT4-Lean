import AdS5CFT4.Protected.ShearChordEquation
/-! # Dirichlet falloff and canonical boundary momentum at every transverse separation
The UV flux reproduces the independently normalized original Einstein
bulk-to-boundary shear response, not just its integral or its radial power. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearChord
open Real Filter Set
open scoped Topology
def aa (z r t u:ℝ):=z^2+r^2+t^2+u^2
def bb (z r:ℝ):=2*z*r
def radicand (z r t u:ℝ):=(aa z r t u)^2-(bb z r)^2
def delta (z r t u:ℝ):=√(radicand z r t u)
def cap (z r t u:ℝ):=2*r^4/(π*delta z r t u*(aa z r t u+delta z r t u)^2)
def dDelta (z r t u:ℝ):=(2*z*aa z r t u-2*r*bb z r)/delta z r t u
def dCap (z r t u:ℝ):= -(cap z r t u)*(dDelta z r t u/delta z r t u+2*(2*z+dDelta z r t u)/(aa z r t u+delta z r t u))
lemma rad_factor (z r t u:ℝ):radicand z r t u=((z-r)^2+t^2+u^2)*((z+r)^2+t^2+u^2):=by unfold radicand aa bb;ring
lemma rpositive {z r t u:ℝ} (hz:0<z) (hr:0<r) (A:0<(z-r)^2+t^2+u^2):
    0<radicand z r t u:=by rw [rad_factor];apply mul_pos A;positivity
lemma rationalized {z r t u:ℝ} (hz:0<z) (hr:0<r) (A:0<(z-r)^2+t^2+u^2):
    K z r t u=z^4*cap z r t u:=by
  have P:=rpositive hz hr A;have D:0<delta z r t u:=sqrt_pos.mpr P
  have B:0<bb z r:=by unfold bb;positivity
  have C:0<aa z r t u:=by unfold aa;positivity
  have X:d (chord z r t u)=delta z r t u/bb z r:=by
    have U:chord z r t u^2-1=radicand z r t u/(bb z r)^2:=by
      change (aa z r t u/bb z r)^2-1=_;unfold radicand;field_simp [B.ne'] <;> ring
    rw [d,U,sqrt_div P.le,Real.sqrt_sq B.le,delta]
  rw [K,from_geodesic (chord_pos hz hr A),X,cap]
  change r/(4*π)*(z*(1/(delta z r t u/bb z r*(aa z r t u/bb z r+delta z r t u/bb z r)^2)))=_
  rw [←add_div];field_simp [B.ne',D.ne',(add_pos C D).ne',pi_ne_zero];unfold bb;ring
private lemma aaD (z r t u:ℝ):HasDerivAt (fun w=>aa w r t u) (2*z) z:=by
  simpa [aa] using ((((hasDerivAt_pow 2 z).add_const (r^2)).add_const (t^2)).add_const (u^2))
private lemma bbD (z r:ℝ):HasDerivAt (fun w=>bb w r) (2*r) z:=by simpa [bb] using (((hasDerivAt_id z).const_mul 2).mul_const r)
private lemma rootD {z r t u:ℝ} (P:0<radicand z r t u):
    HasDerivAt (fun w=>delta w r t u) (dDelta z r t u) z:=by
  have H:=((((aaD z r t u).pow 2).sub ((bbD z r).pow 2)).sqrt P.ne')
  apply H.congr_deriv;unfold dDelta delta radicand;simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,Pi.pow_apply];ring
private lemma capD {z r t u:ℝ} (P:0<radicand z r t u) (A:0<aa z r t u):
    HasDerivAt (fun w=>cap w r t u) (dCap z r t u) z:=by
  have D:0<delta z r t u:=sqrt_pos.mpr P
  have H:=(hasDerivAt_const z (2*r^4)).div (((rootD P).const_mul π).mul (((aaD z r t u).add (rootD P)).pow 2))
    (by change π*delta z r t u*(aa z r t u+delta z r t u)^2≠0;positivity)
  apply H.congr_deriv;unfold dCap cap;simp only [Pi.add_apply,Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [D.ne',(add_pos A D).ne',pi_ne_zero] <;> ring

theorem canonical_boundary {r:ℝ} (hr:0<r) (t u:ℝ):
    Tendsto (fun z=>deriv (fun w=>K w r t u) z/z^3) (𝓝[>] (0:ℝ))
     (𝓝 (AdS5CFT4.Gauge.ShearPlane.K r t u)):=by
  have a:0<aa 0 r t u:=by unfold aa;positivity
  have d0:delta 0 r t u=aa 0 r t u:=by unfold delta radicand;rw [show bb 0 r=0 by simp [bb]];simp [sqrt_sq a.le]
  have cc:ContinuousAt (fun z=>4*cap z r t u+z*dCap z r t u) 0:=by
    have D:delta 0 r t u≠0:=d0 ▸ a.ne'
    have hdel:Continuous (fun z=>delta z r t u):=by unfold delta radicand aa bb;fun_prop
    have haa:Continuous (fun z=>aa z r t u):=by unfold aa;fun_prop
    have hbb:Continuous (fun z=>bb z r):=by unfold bb;fun_prop
    have SD:0<delta 0 r t u:=d0 ▸ a
    unfold dCap cap dDelta;fun_prop (disch:=first | positivity | simp [D,pi_ne_zero,(add_pos a SD).ne'])
  have L:4*cap 0 r t u+0*dCap 0 r t u=AdS5CFT4.Gauge.ShearPlane.K r t u:=by
    rw [cap,d0];unfold AdS5CFT4.Gauge.ShearPlane.K AdS5CFT4.Gauge.ShearPlane.den
    have E:aa 0 r t u=r^2+(t^2+u^2):=by unfold aa;ring
    rw [←E];field_simp [a.ne',pi_ne_zero] <;> ring
  rw [←L];apply (cc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with z hz lo
  change 0<z at hz
  have away (w:ℝ) (hw:w<r):0<(w-r)^2+t^2+u^2:=by nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hw.ne),sq_nonneg t,sq_nonneg u]
  have E:(fun w=>K w r t u)=ᶠ[𝓝 z] fun w=>w^4*cap w r t u:=by
    filter_upwards [Ioo_mem_nhds hz lo] with w hw using rationalized hw.1 hr (away w hw.2)
  have A:0<aa z r t u:=by unfold aa;positivity
  rw [E.deriv_eq,show deriv (fun w=>w^4*cap w r t u) z=_ from ((hasDerivAt_pow 4 z).mul (capD (rpositive hz hr (away z lo)) A)).deriv]
  dsimp;field_simp [(show 0<z from hz).ne'] <;> ring
end AdS5CFT4.Protected.Witten.ShearChord
#print axioms AdS5CFT4.Protected.Witten.ShearChord.canonical_boundary
