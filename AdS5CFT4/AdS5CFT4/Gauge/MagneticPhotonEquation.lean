import AdS5CFT4.Gauge.MagneticPhotonRadial
/-! From the true regular Volterra solution obtain the full
original compact transverse ODE, with actual ordinary radial jets.
Physical L,H restoration is explicitly the transformation of the
historically checked CurrentHorizonMaxwell original EF row. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticPhoton
open Complex Real Filter Set
open BulkSound (extn ext_val ext_cont)
open ShearVolterra (Seg)
open scoped Topology
def second(z:Par)(x:ℝ):ℂ:=
  (2*z.1*extn (slope z) x+z.2*A z x-flux z x+4*(x:ℂ)^3*extn (slope z) x)/(h x:ℂ)

theorem second_actual {z:Par}(G:good z){x:ℝ}(hx:x∈Ioo 0 1):
    HasDerivAt (extn (slope z)) (second z x) x:=by
  have hp:0<h x:=sub_pos.mpr (by simpa using pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num:4≠0))
  have E:(fun t=>extn (slope z) t)=ᶠ[𝓝 x]
      (fun t=>(z.1*A z t-(t:ℂ)*flux z t)/(h t:ℂ)):=by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    let v:Seg:=⟨t,⟨ht.1.le,ht.2.le⟩⟩
    have B:=radial_identity G v ht.1
    have P:0<h t:=by unfold h;exact sub_pos.mpr (by simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by norm_num:4≠0))
    exact (eq_div_iff (ofReal_ne_zero.mpr P.ne')).mpr (by linear_combination B)
  have H:HasDerivAt (fun t=> (h t:ℂ)) (-4*(x:ℂ)^3) x:=by
    unfold h
    convert (((hasDerivAt_pow 4 x).const_sub 1).ofReal_comp) using 1 <;>push_cast <;>ring
  have D:=((A_jet z x).const_mul z.1).sub
    (((hasDerivAt_id' x).ofReal_comp).fun_mul (flux_jet z hx.1 hx.2.le))
  have F:=D.div H (ofReal_ne_zero.mpr hp.ne')
  apply (F.congr_of_eventuallyEq E).congr_deriv
  unfold second g
  have B:=radial_identity G (⟨x,⟨hx.1.le,hx.2.le⟩⟩:Seg) hx.1
  change (h x:ℂ)*extn (slope z) x=z.1*A z x-(x:ℂ)*flux z x at B
  simp only [Pi.sub_apply]
  rw [←B]
  push_cast
  field_simp [ofReal_ne_zero.mpr hp.ne',ofReal_ne_zero.mpr hx.1.ne'] <;>ring

theorem actual_compact_transverse {z:Par}(G:good z){x:ℝ}(hx:x∈Ioo 0 1):
    (x:ℂ)*(h x:ℂ)*second z x-
      (1+3*(x:ℂ)^4+2*z.1*(x:ℂ))*extn (slope z) x+
      (z.1-z.2*(x:ℂ))*A z x=0:=by
  have B:=radial_identity G (⟨x,⟨hx.1.le,hx.2.le⟩⟩:Seg) hx.1
  change (h x:ℂ)*extn (slope z) x=z.1*A z x-(x:ℂ)*flux z x at B
  have hp:0<h x:=sub_pos.mpr (by simpa using pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num:4≠0))
  have Q:(h x:ℂ)*second z x=
    2*z.1*extn (slope z) x+z.2*A z x-flux z x+4*(x:ℂ)^3*extn (slope z) x:=by
    unfold second
    field_simp [ofReal_ne_zero.mpr hp.ne']
  rw [mul_assoc,Q]
  unfold h at B
  push_cast at B
  linear_combination -B

theorem actual_physical_flux {z:Par}(G:good z){L H g2 r:ℝ}(lp:0<L)(Hp:0<H)
    (gp:0<g2)(hr:H≤r):
    let x:=H/r;
    -((r/L/g2:ℝ):ℂ)*(z.1*(H:ℂ)/(L:ℂ)^2*A z x+
      (((r^2-H^4/r^2)/L^2:ℝ):ℂ)*(( -H/r^2:ℝ):ℂ)*extn (slope z) x)
     = -((H^2/(L^3*g2):ℝ):ℂ)*flux z x:=by
  intro x
  have rp:=Hp.trans_le hr
  have xp:0<x:=div_pos Hp rp
  have x1:x≤1:=(div_le_one rp).mpr hr
  have B:=radial_identity G (⟨x,⟨xp.le,x1⟩⟩:Seg) xp
  change (h x:ℂ)*extn (slope z) x=z.1*A z x-(x:ℂ)*flux z x at B
  have X:(x:ℂ)≠0:=ofReal_ne_zero.mpr xp.ne'
  calc
    _ = -((H^2/(L^3*g2):ℝ):ℂ)*((z.1*A z x-(h x:ℂ)*extn (slope z) x)/(x:ℂ)):=by
      dsimp only [x]
      unfold h
      push_cast
      field_simp [ofReal_ne_zero.mpr lp.ne',ofReal_ne_zero.mpr Hp.ne',
        ofReal_ne_zero.mpr gp.ne',ofReal_ne_zero.mpr rp.ne'] <;>ring
    _=_:=by rw [B];field_simp [X] <;>ring

#print axioms second_actual
#print axioms actual_compact_transverse
#print axioms actual_physical_flux
end AdS5CFT4.Gauge.MagneticPhoton
