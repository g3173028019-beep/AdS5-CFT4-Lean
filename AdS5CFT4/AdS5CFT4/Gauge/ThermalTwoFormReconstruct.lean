import AdS5CFT4.Gauge.ThermalTwoFormBoundary
/-! Lift each actual compact solution back to all original EF
first-order two-form rows (not just a scalar ODE surrogate). The
local derivatives of reconstructed Q,R are justified from genuine
C² P, with the signed mass mL=4 fixed independently. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalTwoForm
open Real Filter Set
open AdS5CFT4.Moduli.Black
open scoped Topology

def reconstructQ(H:ℝ)(P:ℝ→ℝ)(r:ℝ):ℝ:=-A H r*deriv P r/4
def reconstructR(L:ℝ)(P:ℝ→ℝ)(r:ℝ):ℝ:=L^2/(4*r)*deriv P r

theorem actual_reconstructed_rows {L H r:ℝ}(hl:0<L)(hr:0<r)(P:ℝ→ℝ)
    (dp:DifferentiableAt ℝ P r)(ddp:DifferentiableAt ℝ (deriv P) r)
    (eq:deriv (fun s=>A H s*deriv P s) r=16*P r/r):
    FirstOrder L H r (mass4 L) P (reconstructQ H P) (reconstructR L P):=by
  have J:= (A_jet H hr).fun_mul ddp.hasDerivAt
  have Q:HasDerivAt (reconstructQ H P) (-4*P r/r) r:=by
    have E:HasDerivAt (fun s=>A H s*deriv P s) (16*P r/r) r:=by rw [←eq];exact J.differentiableAt.hasDerivAt
    convert E.neg.div_const 4 using 1
    · funext t;unfold reconstructQ;simp only [Pi.neg_apply];ring
    · ring
  have T:DifferentiableAt ℝ (fun s:ℝ=>L^2/(4*s)) r:=by fun_prop (disch:=positivity)
  have R:DifferentiableAt ℝ (reconstructR L P) r:=T.fun_mul ddp
  rw [actual_rows hl hr dp.hasDerivAt Q R.hasDerivAt,mass4,reconstructQ,reconstructR]
  rw [show -(L/r)*lapse L H r*deriv P r= -(A H r/L)*deriv P r by
      rw [neg_mul,actual_lapse_coefficient hl hr] <;>ring]
  refine ⟨?_,?_,?_⟩ <;>field_simp [hl.ne',hr.ne'] <;>ring

def pulled(H:ℝ)(U:ℝ→ℝ)(r:ℝ):ℝ:=U (xUV H r)
theorem pulled_diff {H r:ℝ}(hH:0<H)(hr:H<r){U:ℝ→ℝ}(h:Solution U):
    DifferentiableAt ℝ (pulled H U) r:=
  (h.d1 _ (actual_range hH hr)).comp r (x_jet H (hH.trans hr)).differentiableAt
theorem pulled_second {H r:ℝ}(hH:0<H)(hr:H<r){U:ℝ→ℝ}(h:Solution U):
    DifferentiableAt ℝ (deriv (pulled H U)) r:=by
  have E:deriv (pulled H U)=ᶠ[𝓝 r](fun s=>deriv U (xUV H s)*xD H s):=
    (eventually_gt_nhds hr).mono (fun s hs=>((h.d1 _ (actual_range hH hs)).hasDerivAt.comp s (x_jet H (hH.trans hs))).deriv)
  have J:DifferentiableAt ℝ (fun s=>deriv U (xUV H s)*xD H s) r:=
    ((h.d2 _ (actual_range hH hr)).comp r (x_jet H (hH.trans hr)).differentiableAt).fun_mul (xd_jet H (hH.trans hr)).differentiableAt
  exact J.congr_of_eventuallyEq E

theorem all_pulled_modes {L H r:ℝ}(hl:0<L)(hH:0<H)(hr:H<r){U:ℝ→ℝ}(h:Solution U):
    FirstOrder L H r (mass4 L) (pulled H U) (reconstructQ H (pulled H U)) (reconstructR L (pulled H U)):=by
  apply actual_reconstructed_rows hl (hH.trans hr) (pulled H U) (pulled_diff hH hr h) (pulled_second hH hr h)
  exact (physical_compact_equiv hH hr U h.d1 h.d2).mpr (h.eom _ (actual_range hH hr))
theorem true_normalizable_mode {L H r:ℝ}(hl:0<L)(hH:0<H)(hr:H<r):
    FirstOrder L H r (mass4 L) (pulled H mode2) (reconstructQ H (pulled H mode2)) (reconstructR L (pulled H mode2)):=
  all_pulled_modes hl hH hr actual_modes.2
#print axioms actual_reconstructed_rows
#print axioms all_pulled_modes
#print axioms true_normalizable_mode
end AdS5CFT4.Gauge.ThermalTwoForm
