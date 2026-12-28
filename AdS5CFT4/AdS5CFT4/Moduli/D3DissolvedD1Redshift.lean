import AdS5CFT4.Moduli.D3ProbeQuartic
import AdS5CFT4.Moduli.D3MultiThroatScales
noncomputable section
namespace AdS5CFT4.Moduli.Multi.DissolvedD1
open Real Set Filter
open scoped Topology

def excess(T b H:ℝ):ℝ:=-Probe4.magLag T H b
lemma exact_excess {H:ℝ}(hp:0<H)(T b:ℝ):excess T b H=T*b^2/(1+sqrt (1+H*b^2)):=by
  have p:0<1+H*b^2:=by positivity
  have W:=sq_sqrt p.le
  unfold excess
  rw [(Probe4.lagrangians hp T b).1]
  apply (eq_div_iff (by positivity:1+sqrt (1+H*b^2)≠0)).mpr
  have K:(sqrt (1+H*b^2)-1)*(1+sqrt (1+H*b^2))=H*b^2:=by nlinarith [W]
  calc _=(T/H)*((sqrt (1+H*b^2)-1)*(1+sqrt (1+H*b^2))):=by ring
       _=_:=by rw [K];field_simp [hp.ne']
def excessSlope(T b H:ℝ):ℝ:= -T*b^4/(2*sqrt (1+H*b^2)*(1+sqrt (1+H*b^2))^2)
theorem actual_excess_jet {H:ℝ}(hp:0<H)(T b:ℝ):HasDerivAt (excess T b) (excessSlope T b H) H:=by
  have P:0<1+H*b^2:=by positivity
  have R:HasDerivAt (fun x:ℝ=>1+x*b^2) (b^2) H:=by simpa using ((hasDerivAt_id H).mul_const (b^2)).const_add 1
  have S:=((R.sqrt P.ne').const_add 1)
  have D:1+sqrt (1+H*b^2)≠0:=by positivity
  have J:=(hasDerivAt_const H (T*b^2)).div S D
  have E:excess T b=ᶠ[𝓝 H] (fun x:ℝ=>T*b^2/(1+sqrt (1+x*b^2))):=by
    filter_upwards [Ioi_mem_nhds hp] with x xp
    exact exact_excess xp T b
  apply (J.congr_of_eventuallyEq E).congr_deriv
  unfold excessSlope
  try simp only [id_eq]
  field_simp [(sqrt_pos.mpr P).ne',D] <;>ring
theorem actual_excess_force_sign {T H b:ℝ}(tp:0<T)(hp:0<H)(bn:b≠0):
    deriv (excess T b) H<0:=by
  rw [(actual_excess_jet hp T b).deriv]
  unfold excessSlope
  have B:0<b^4:=by rw [show b^4=(b^2)^2 by ring]; exact sq_pos_of_ne_zero (pow_ne_zero _ bn)
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos tp B]) (by positivity)
def singleWarp (h Q r:ℝ):ℝ:=h+Q/r^4
theorem radial_magnetic_force {T b h Q r:ℝ}(tp:0<T)(bn:b≠0)(h0:0≤h)(qp:0<Q)(rp:0<r):
  deriv (fun x:ℝ=>excess T b (singleWarp h Q x)) r>0:=by
  have Hp:0<singleWarp h Q r:=by unfold singleWarp;positivity
  have D:HasDerivAt (singleWarp h Q) (-4*Q/r^5) r:=by
    unfold singleWarp
    apply (((hasDerivAt_const r Q).div ((hasDerivAt_id r).pow 4) (pow_ne_zero _ rp.ne')).const_add h).congr_deriv
    simp only [id_eq,Pi.pow_apply];field_simp [rp.ne'] <;>ring
  change deriv (excess T b ∘ singleWarp h Q) r>0
  rw [((actual_excess_jet Hp T b).comp r D).deriv]
  have E:excessSlope T b (singleWarp h Q r)<0:=by
    rw [←(actual_excess_jet Hp T b).deriv]
    exact actual_excess_force_sign tp Hp bn
  exact mul_pos_of_neg_of_neg E (div_neg_of_neg_of_pos (by nlinarith) (pow_pos rp _))
theorem actual_local_redshift {N:ℕ}(h T b:ℝ)(bn:b≠0)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)
  (j:Fin N)(qp:0<Q j)(sep:Function.Injective P)(v:D3Transverse)(vn:‖v‖=1):
  Tendsto (fun e:ℝ=>excess T b (multiWarp h P Q (P j+e • v))/e^2) (𝓝[>]0)
    (𝓝 (T*|b|/sqrt (Q j))):=by
  have V:v≠0:=by intro h;rw [h,norm_zero] at vn;norm_num at vn
  have L:Tendsto (fun e:ℝ=>localWarp h P Q j e v) (𝓝[>]0) (𝓝 (Q j)):=by
    simpa [vn] using localWarp_limit h P Q j sep v V
  have I:Tendsto (fun e:ℝ=>e) (𝓝[>]0) (𝓝 0):=nhdsWithin_le_nhds
  have P0:0<Q j*b^2:=mul_pos qp (sq_pos_of_ne_zero bn)
  have D:Tendsto (fun e:ℝ=>e^2+sqrt (e^4+localWarp h P Q j e v*b^2)) (𝓝[>]0) (𝓝 (sqrt (Q j*b^2))):=by
    have W:=Real.continuous_sqrt.continuousAt.tendsto.comp ((I.pow 4).add (L.mul_const (b^2)))
    simpa using (I.pow 2).add W
  have J:=(tendsto_const_nhds : Tendsto (fun _:ℝ=>T*b^2) (𝓝[>]0) (𝓝 (T*b^2))).div D (sqrt_pos.mpr P0).ne'
  rw [sqrt_mul qp.le,sqrt_sq_eq_abs] at J
  have E:T*b^2/(sqrt (Q j)*|b|)=T*|b|/sqrt (Q j):=by
    rw [←sq_abs b]
    field_simp [(sqrt_pos.mpr qp).ne',abs_ne_zero.mpr bn] <;>ring
  rw [E] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),L (Ioi_mem_nhds qp)] with e he hh
  have ep:0<e:=he
  let H:=multiWarp h P Q (P j+e • v)
  have hp:0<H:=pos_of_mul_pos_right (show 0<e^4*H from hh) (by positivity)
  have W:e^2+sqrt (e^4+localWarp h P Q j e v*b^2)=e^2*(1+sqrt (1+H*b^2)):=by
    rw [show e^4+localWarp h P Q j e v*b^2=e^4*(1+H*b^2) by unfold localWarp H;ring,
      sqrt_mul (pow_nonneg ep.le 4),show e^4=(e^2)^2 by ring,sqrt_sq (sq_nonneg e)]
    ring
  change T*b^2/(e^2+sqrt (e^4+localWarp h P Q j e v*b^2))=excess T b H/e^2
  rw [W,exact_excess hp]
  field_simp [ep.ne',show 1+sqrt (1+H*b^2)≠0 by positivity] <;>ring
def magneticFlux (α A:ℝ)(k:ℤ):ℝ:=stringScale α*(2*π*(k:ℝ)/A)
theorem measured_D1_coefficient {gs α A:ℝ}(gp:0<gs)(ap:0<α)(Ap:0<A)(k:ℤ):
    A*Probe4.tension3 gs α*|magneticFlux α A k|=|(k:ℝ)|/(2*π*gs*α):=by
  unfold magneticFlux Probe4.tension3 stringScale
  rw [abs_mul,abs_of_pos (by positivity:0<2*π*α),abs_div,abs_of_pos Ap,abs_mul,abs_of_pos (by positivity:0<2*π)]
  field_simp [gp.ne',ap.ne',Ap.ne',pi_ne_zero] <;>ring
#print axioms actual_excess_jet
#print axioms actual_excess_force_sign
#print axioms radial_magnetic_force
#print axioms actual_local_redshift
#print axioms measured_D1_coefficient
end AdS5CFT4.Moduli.Multi.DissolvedD1
