import AdS5CFT4.Gauge.ThermalTwoFormHodge
import AdS5CFT4.Protected.IIBThreeFormMassProjector
/-! Physical k=0 massive IIB branch mL=4 (the other zero-mass
cohomological/gauge sector is not identified with this dynamical
mode). Static first-order fields in regular EF coordinates yield
an exact simple nonzero-source solution P=(r/H)^4. Its electric
component Q vanishes at the horizon and its radial companion R
is smooth and finite. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalTwoForm
open Real Filter Set
open AdS5CFT4.Moduli.Black
open scoped Topology
def mass4(L:ℝ):ℝ:=4/L
theorem actual_signed_mass(L:ℝ):
    AdS5CFT4.Protected.KK.ThreeForm.mPlus 0 L=(mass4 L:ℂ):=by
  simp [AdS5CFT4.Protected.KK.ThreeForm.mPlus,mass4]
def A(H r:ℝ):ℝ:=r-H^4/r^3
theorem actual_lapse_coefficient {L r:ℝ}(hl:0<L)(hr:0<r)(H:ℝ):
    (L/r)*lapse L H r=A H r/L:=by
  unfold A lapse
  field_simp [hl.ne',hr.ne'] <;>ring

def regularP(H r:ℝ):ℝ:=r^4/H^4
def regularQ(H r:ℝ):ℝ:=1-regularP H r
def regularR(L H r:ℝ):ℝ:=L^2*r^2/H^4

theorem P_jet(H r:ℝ):HasDerivAt (regularP H) (4*r^3/H^4) r:=by
  exact (hasDerivAt_pow 4 r).div_const _
theorem Q_jet(H r:ℝ):HasDerivAt (regularQ H) (-4*r^3/H^4) r:=by
  convert (P_jet H r).const_sub 1 using 1 <;>first | rfl | funext t;rfl | ring
theorem R_jet(L H r:ℝ):HasDerivAt (regularR L H) (2*L^2*r/H^4) r:=by
  convert (((hasDerivAt_pow 2 r).const_mul (L^2)).div_const (H^4)) using 1 <;>first | funext t;unfold regularR;ring | ring

theorem actual_regular_solution {L H r:ℝ}(hl:0<L)(hH:0<H)(hr:0<r):
    FirstOrder L H r (mass4 L) (regularP H) (regularQ H) (regularR L H):=by
  rw [actual_rows hl hr (P_jet H r) (Q_jet H r) (R_jet L H r)]
  unfold mass4 regularQ regularP regularR lapse
  refine ⟨?_,?_,?_⟩ <;>field_simp [hl.ne',hH.ne',hr.ne'] <;>ring

theorem exact_horizon {L H:ℝ}(hl:0<L)(hH:0<H):
    regularP H H=1 ∧ regularQ H H=0 ∧regularR L H H=L^2/H^2 ∧
    FirstOrder L H H (mass4 L) (regularP H) (regularQ H) (regularR L H):=by
  refine ⟨?_,?_,?_,actual_regular_solution hl hH hH⟩ <;>
    simp [regularQ,regularP,regularR,hH.ne'] <;>field_simp [hH.ne'] <;>ring

theorem genuine_r_equation {L H r:ℝ}(hl:0<L)(hH:0<H)(hr:H<r)
    {P Q R:ℝ→ℝ}
    (dp:∀s>H,DifferentiableAt ℝ P s)(dq:∀s>H,DifferentiableAt ℝ Q s)
    (dr:∀s>H,DifferentiableAt ℝ R s)
    (E:∀s>H,FirstOrder L H s (mass4 L) P Q R):
    deriv (fun s=>A H s*deriv P s) r=16*P r/r ∧
      R r=L^2/(4*r)*deriv P r:=by
  have rp:=hH.trans hr
  have eq:(fun s=>A H s*deriv P s)=ᶠ[𝓝 r](fun s=> -4*Q s):=by
    filter_upwards [eventually_gt_nhds hr] with s hs
    obtain ⟨J,_,_⟩:=
      (actual_rows hl (hH.trans hs) (dp s hs).hasDerivAt (dq s hs).hasDerivAt (dr s hs).hasDerivAt).mp (E s hs)
    rw [neg_mul,actual_lapse_coefficient hl (hH.trans hs)] at J
    unfold mass4 at J
    field_simp [hl.ne'] at J
    linarith
  have ⟨_,R0,J⟩:=(actual_rows hl rp (dp r hr).hasDerivAt (dq r hr).hasDerivAt (dr r hr).hasDerivAt).mp (E r hr)
  rw [eq.deriv_eq,((dq r hr).hasDerivAt.const_mul (-4)).deriv]
  unfold mass4 at R0 J
  constructor
  · field_simp [hl.ne',rp.ne'] at J ⊢
    linear_combination 4*J
  · field_simp [hl.ne',rp.ne'] at R0 ⊢
    linear_combination -R0

/-- The explicit solution has UV source coefficient exactly one in
the dimensionless compact coordinate x=(H/r)^4. The nonzero source
is not called a source-free matched scalar. -/
def xUV(H r:ℝ):ℝ:=H^4/r^4
theorem true_UV_unit {H r:ℝ}(hH:0<H)(hr:0<r):
    xUV H r*regularP H r=1:=by
  unfold xUV regularP;field_simp [hH.ne',hr.ne']
theorem true_UV_source {H:ℝ}(hH:0<H):
    Tendsto (fun r=>xUV H r*regularP H r) atTop (𝓝 1):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (true_UV_unit hH hr).symm

#print axioms actual_signed_mass
#print axioms actual_regular_solution
#print axioms exact_horizon
#print axioms genuine_r_equation
#print axioms true_UV_source
end AdS5CFT4.Gauge.ThermalTwoForm
