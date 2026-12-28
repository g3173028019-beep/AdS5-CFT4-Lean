import AdS5CFT4.Gauge.IIBShearMomentum
/-! # Variation of the fourth-order shear action on the Einstein branch
The once-integrated field equation is the Ostrogradsky momentum
p=∂L/∂φ′−d(∂L/∂φ″)/dr. Both partials and the total derivative are
taken on actual radial functions, before substitution of the background
solution. No shear coupling is inferred from ∂W/∂R alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
theorem b_jet {r:ℝ} (hr:0<r) (H:ℝ):HasDerivAt (B2 H) (b1 H r) r:=by
  have Y:=hasDerivAt_id' r
  have D:=((((Y.pow 4).sub_const (H^4)).const_mul (8*H^8)).mul (((Y.pow 4).const_mul 2).sub_const (H^4))).div (Y.pow 10) (by simpa using pow_ne_zero 10 hr.ne')
  apply D.congr_deriv;simp [b1,Pi.pow_apply];field_simp [hr.ne'] <;>ring
theorem c_jet {r:ℝ} (hr:0<r) (H:ℝ):HasDerivAt (C2 H) (c1 H r) r:=by
  have Y:=hasDerivAt_id' r
  have D:=((((Y.pow 4).sub_const (H^4)).pow 2).const_mul (4*H^8)).div (Y.pow 9) (by simpa using pow_ne_zero 9 hr.ne')
  apply D.congr_deriv;simp [c1,Pi.pow_apply];field_simp [hr.ne'] <;>ring
theorem velocity_jets {H r:ℝ} (hH:0<H) (hr:H<r):HasDerivAt (v0 H) (v1 H r) r ∧ HasDerivAt (v1 H) (v2 H r) r:=by
  have Y:=hasDerivAt_id' r
  have a:=hH.trans hr;have b:=lapse_gap hH hr
  have U0:=(Y.pow 4).sub_const (H^4)
  constructor
  · have D:=(hasDerivAt_const r (H^3)).div (Y.mul U0) (by simpa using mul_ne_zero a.ne' b.ne')
    apply D.congr_deriv;simp [v1,Pi.pow_apply];field_simp [a.ne',b.ne'] <;>ring
  · have D:=((((Y.pow 4).const_mul 5).sub_const (H^4)).const_mul (-H^3)).div ((Y.pow 2).mul (U0.pow 2))
                (by simpa using mul_ne_zero (pow_ne_zero 2 a.ne') (pow_ne_zero 2 b.ne'))
    apply D.congr_deriv;simp [v2,Pi.pow_apply];field_simp [a.ne',b.ne'] <;>ring
def Pv (H r v d:ℝ):=2*A2 H r*v+B2 H r*d
def Pd (H r v d:ℝ):=B2 H r*v+2*C2 H r*d
theorem first_action (H r v d η ζ:ℝ):HasDerivAt (fun e:ℝ=>kinetic H r (v+e*η) (d+e*ζ)) (Pv H r v d*η+Pd H r v d*ζ) 0:=by
  have e:=hasDerivAt_id' (0:ℝ)
  have a:=(e.mul_const η).const_add v;have b:=(e.mul_const ζ).const_add d
  have D:=(((a.pow 2).const_mul (A2 H r)).add (((a.const_mul (B2 H r)).mul b))).add ((b.pow 2).const_mul (C2 H r))
  apply D.congr_deriv;simp [Pv,Pd,Pi.pow_apply];ring
theorem ostrogradsky {H r:ℝ} (hr:0<r) {V D:ℝ→ℝ} {v d e:ℝ} (hv:HasDerivAt V d r) (hd:HasDerivAt D e r) (val:V r=v) (acc:D r=d):
    Pv H r v d-deriv (fun s=>Pd H s (V s) (D s)) r=momentum H r v d e:=by
  have q:=((b_jet hr H).mul hv).add (((c_jet hr H).const_mul 2).mul hd)
  have E:deriv (fun s=>Pd H s (V s) (D s)) r=_:=q.deriv
  rw [E];simp [Pv,momentum,val,acc];ring
/-- Local first variational identity with the external boundary term.
The source derivative at the boundary is kept until its coefficient
is shown to vanish. -/
theorem first_boundary {H r:ℝ} (hr:0<r) {V D β:ℝ→ℝ} {v d e η ζ:ℝ}
    (hv:HasDerivAt V d r) (hd:HasDerivAt D e r) (val:V r=v) (acc:D r=d)
    (hb:HasDerivAt β ζ r) (hb0:β r=η):
    Pv H r v d*η+Pd H r v d*ζ=momentum H r v d e*η+deriv (fun u=>Pd H u (V u) (D u)*β u) r:=by
  have q:=((b_jet hr H).mul hv).add (((c_jet hr H).const_mul 2).mul hd)
  have E:deriv (fun s=>Pd H s (V s) (D s)*β s) r=_:=(q.mul hb).deriv
  rw [E];simp [Pv,Pd,momentum,val,acc,hb0];ring
#print axioms velocity_jets
#print axioms first_boundary
end AdS5CFT4.Gauge.IIBShear
