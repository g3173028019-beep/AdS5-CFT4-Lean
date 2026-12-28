import AdS5CFT4.Gauge.STULongEFPhysicalKernels
import AdS5CFT4.Gauge.STULongEFFourierSource
/-! Actual physical ingoing EF axion radial equation at nonzero
temperature. Retain explicit metric/scalar current source terms.
For a genuinely C² regular profile the horizon derivative is
fixed by the exact ordinary divergence, except at the exceptional
frequency s=−2πT. This is local regularity, not a full tower claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
structure EFMode where
  s:ℂ
  k:ℂ
  ψ:ℝ→ℂ
  ψD:ℝ→ℂ
  Sv:ℝ→ℂ
  Sr:ℝ→ℂ
  Sz:ℝ→ℂ
def JvMode(Q:Charge)(i:N)(P:EFMode)(r:ℝ):ℂ:=(efH Q i r:ℂ)*P.ψD r+P.Sv r
def JrMode(Q:Charge)(M:ℝ)(i:N)(P:EFMode)(r:ℝ):ℂ:=
  (efK Q M i r:ℂ)*P.ψD r+P.s*(efH Q i r:ℂ)*P.ψ r+P.Sr r
def JzMode(Q:Charge)(i:N)(P:EFMode)(r:ℝ):ℂ:=Complex.I*P.k*(efW Q i r:ℂ)*P.ψ r+P.Sz r
def efResid(Q:Charge)(M:ℝ)(i:N)(P:EFMode)(r:ℝ):ℂ:=
  P.s*JvMode Q i P r+deriv (JrMode Q M i P) r+Complex.I*P.k*JzMode Q i P r
def efDiv(Q:Charge)(M:ℝ)(i:N)(P:EFMode)(v r z:ℝ):ℂ:=
  deriv (fun t=>wave P.s P.k (JvMode Q i P) t r z) v+
    deriv (fun t=>wave P.s P.k (JrMode Q M i P) v t z) r+
    deriv (wave P.s P.k (JzMode Q i P) v r) z
theorem true_ef_mode_eq(Q:Charge)(M:ℝ)(i:N)(P:EFMode)(v r z:ℝ)
    (J:DifferentiableAt ℝ (JrMode Q M i P) r):
    efDiv Q M i P v r z=phase P.s P.k v z*efResid Q M i P r:=by
  unfold efDiv efResid
  rw [(time_jet _ _ _ _ _ _).deriv,(radial_jet _ _ J.hasDerivAt _ _).deriv,(space_jet _ _ _ _ _ _).deriv]
  unfold wave;ring
theorem physical_principal_read{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:N)(P:EFPertAt):
    let R:=rootP Q r
    let c0:=cEF Q r
    let f:=fEF Q M 1 r
    let B:=bRat Q r
    let x:=xRat Q r i
    principalV R c0 B x P=(efH Q i r:ℝ) • P.ψD∧
    principalR R c0 f B x P=(efK Q M i r:ℝ) • P.ψD+(efH Q i r:ℝ) • (P.s*P.ψ)∧
    principalZ R c0 B x P=(efW Q i r:ℝ) • (Complex.I*P.k*P.ψ):=by
  have E:=physical_EF_kernels (M:=M) rp qp i
  dsimp only at E ⊢
  unfold principalV principalR principalZ
  rw [E.1,E.2.1,E.2.2]
  exact ⟨rfl,rfl,rfl⟩
def Hprime(Q:Charge)(i:N)(r:ℝ):ℝ:=efH Q i r*(r*c Q r-4*r/bPoly Q r i)
theorem actual_horizon_row{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:N)(P:EFMode)
    (J:HasDerivAt P.ψ (P.ψD h) h)(K:DifferentiableAt ℝ P.ψD h)
    (S:DifferentiableAt ℝ P.Sr h):
    efResid Q (horizonM Q h) i P h=
      2*(P.s+((2*π*Temp Q 1 h:ℝ):ℂ))*(efH Q i h:ℂ)*P.ψD h+
      (P.s*(Hprime Q i h:ℂ)-P.k^2*(efW Q i h:ℂ))*P.ψ h+
      P.s*P.Sv h+deriv P.Sr h+Complex.I*P.k*P.Sz h:=by
  have KJ:HasDerivAt (fun t=>(efK Q (horizonM Q h) i t:ℂ))
      ((4*π*Temp Q 1 h*efH Q i h:ℝ):ℂ) h:=(efK_jet_horizon hp qp i).ofReal_comp
  have HJ:HasDerivAt (fun t=>(efH Q i t:ℂ)) (Hprime Q i h:ℂ) h:=(efH_jet hp qp i).ofReal_comp
  have D:=((KJ.fun_mul K.hasDerivAt).fun_add ((HJ.const_mul P.s).fun_mul J)).fun_add S.hasDerivAt
  unfold efResid
  rw [show JrMode Q (horizonM Q h) i P=(fun r=>(efK Q (horizonM Q h) i r:ℂ)*P.ψD r+
    P.s*(efH Q i r:ℂ)*P.ψ r+P.Sr r) by rfl,D.deriv]
  rw [efK_zero hp]
  unfold JvMode JzMode
  push_cast
  linear_combination ((P.k)^2*(efW Q i h:ℂ)*P.ψ h)*Complex.I_sq
def horizonRHS(Q:Charge)(h:ℝ)(i:N)(P:EFMode):ℂ:=
  -((P.s*(Hprime Q i h:ℂ)-P.k^2*(efW Q i h:ℂ))*P.ψ h+
      P.s*P.Sv h+deriv P.Sr h+Complex.I*P.k*P.Sz h)/
      (2*(P.s+((2*π*Temp Q 1 h:ℝ):ℂ))*(efH Q i h:ℂ))
theorem horizon_derivative_iff{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:N)(P:EFMode)
    (J:HasDerivAt P.ψ (P.ψD h) h)(K:DifferentiableAt ℝ P.ψD h)(S:DifferentiableAt ℝ P.Sr h)
    (nonres:P.s+((2*π*Temp Q 1 h:ℝ):ℂ)≠0):
    efResid Q (horizonM Q h) i P h=0↔P.ψD h=horizonRHS Q h i P:=by
  rw [actual_horizon_row hp qp i P J K S]
  unfold horizonRHS
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) nonres) (ofReal_ne_zero.mpr (efH_pos hp qp i).ne'))]
  constructor <;>intro E <;>linear_combination E
#print axioms true_ef_mode_eq
#print axioms physical_principal_read
#print axioms actual_horizon_row
#print axioms horizon_derivative_iff
end AdS5CFT4.Gauge.STULongDual
