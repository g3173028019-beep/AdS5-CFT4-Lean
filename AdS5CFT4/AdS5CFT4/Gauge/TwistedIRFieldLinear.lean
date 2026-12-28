import AdS5CFT4.Gauge.TwistedIRBinding
/-! Genuine linearization of the original five-dimensional field
rows with actual parameter families on the equal magnetic product
background. All radial jets are from the actual smooth perturbing
profiles; the independent scalar metric warp perturbation a(r)
is retained and its linear coefficient cancels. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Real Filter
open scoped Topology BigOperators
def warpAlong(L:ℝ)(a:ℝ→ℝ)(ε r:ℝ):ℝ:=r/ell L+ε*a r
def scaled(u:ℝ→ℝ)(ε r:ℝ):ℝ:=ε*u r
def scaledLog(x:ℝ→LogX)(ε r:ℝ)(i:Fin 3):ℝ:=ε*x r i
theorem actual_warp_family_jet(L ε r:ℝ){a ad:ℝ→ℝ}(d:HasDerivAt a (ad r) r):
    HasDerivAt (warpAlong L a ε) (1/ell L+ε*ad r) r:=by
  unfold warpAlong
  simpa using (((hasDerivAt_id' r).div_const (ell L)).fun_add (d.const_mul ε))
theorem actual_family_inner_linear {L r y ddA ddU:ℝ}(hl:0<L)(hy:0<y)
    {a ad u ud:ℝ→ℝ}(x:ℝ→LogX)(hx:∑i:Fin 3,x r i=0)
    (aJ:∀r,HasDerivAt a (ad r) r)(uJ:∀r,HasDerivAt u (ud r) r)
    (aJ1:HasDerivAt ad ddA r)(uJ1:HasDerivAt ud ddU r):
    HasDerivAt (fun ε=>originalInnerResidual L (warpAlong L a ε) (scaled u ε) (scaledLog x ε) r y)
      (10*u r/L^2-ddU-2*ud r/ell L) 0:=by
  have E:(fun ε=>originalInnerResidual L (warpAlong L a ε) (scaled u ε) (scaledLog x ε) r y)=
      breathingResidual L (u r) (ud r) ddU (ad r) (x r):=by
    funext ε
    have A(t:ℝ):HasDerivAt (warpAlong L a ε) (1/ell L+ε*ad t) t:=actual_warp_family_jet L ε t (aJ t)
    have U(t:ℝ):HasDerivAt (scaled u ε) (ε*ud t) t:=(uJ t).const_mul ε
    have Ad:HasDerivAt (fun t=>1/ell L+ε*ad t) (ε*ddA) r:=(aJ1.const_mul ε).const_add (1/ell L)
    have Ud:HasDerivAt (fun t=>ε*ud t) (ε*ddU) r:=uJ1.const_mul ε
    rw [actual_inner_binding hl hy _ A U Ad Ud]
    unfold scaled scaledLog breathingResidual area areaScale
    have H: -1/(L^2/3*exp (2*(ε*u r)))= -3/L^2*exp (-2*ε*u r):=by
      rw [show -2*ε*u r= -(2*(ε*u r)) by ring,exp_neg]
      field_simp [hl.ne',exp_ne_zero] <;>ring
    rw [H]
  rw [E]
  exact actual_breathing_residual_jet L _ _ _ _ _ hx
theorem actual_family_scalar_linear {L r y ddx:ℝ}(hl:0<L)(hy:0<y)
    {a ad u ud:ℝ→ℝ}{x xd:ℝ→LogX}(hx:∑i:Fin 3,x r i=0)
    (aJ:HasDerivAt a (ad r) r)(uJ:HasDerivAt u (ud r) r)(i:Fin 3)
    (xJ:∀r,HasDerivAt (fun t=>x t i) (xd r i) r)
    (xJ1:HasDerivAt (fun t=>xd t i) ddx r):
    HasDerivAt (fun ε=>originalScalarResidual L (warpAlong L a ε) (scaled u ε) (scaledLog x ε) r y i)
      (ddx+2*xd r i/ell L+2*x r i/L^2) 0:=by
  have E:(fun ε=>originalScalarResidual L (warpAlong L a ε) (scaled u ε) (scaledLog x ε) r y i)=
      scalarResidual L (ud r) (ad r) (x r) (xd r) (fun _=>ddx) i (u r):=by
    funext ε
    have A:=actual_warp_family_jet L ε r aJ
    have U:HasDerivAt (scaled u ε) (ε*ud r) r:=uJ.const_mul ε
    have X(t:ℝ):HasDerivAt (fun t=>scaledLog x ε t i) (scaledLog xd ε t i) t:=(xJ t).const_mul ε
    have Xd:HasDerivAt (fun t=>scaledLog xd ε t i) (ε*ddx) r:=xJ1.const_mul ε
    rw [actual_scalar_binding hl hy A U i X Xd]
    unfold scalarResidual scaled scaledLog
    ring
  rw [E]
  exact actual_scalar_residual_jet L _ _ _ _ _ _ hx i
theorem exact_family_enforces_breathing {L r y ddA ddU:ℝ}(hl:0<L)(hy:0<y)
    {a ad u ud:ℝ→ℝ}(x:ℝ→LogX)(hx:∑i:Fin 3,x r i=0)
    (aJ:∀r,HasDerivAt a (ad r) r)(uJ:∀r,HasDerivAt u (ud r) r)
    (aJ1:HasDerivAt ad ddA r)(uJ1:HasDerivAt ud ddU r)
    (R:(fun ε=>originalInnerResidual L (warpAlong L a ε) (scaled u ε) (scaledLog x ε) r y)=ᶠ[𝓝 0] fun _=>0):
    ddU+2*ud r/ell L-breathingMass L*u r=0:=by
  have E:=actual_family_inner_linear hl hy x hx aJ uJ aJ1 uJ1
  have Z:=E.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq R)
  unfold breathingMass
  linear_combination -Z
theorem exact_family_enforces_scalar {L r y ddx:ℝ}(hl:0<L)(hy:0<y)
    {a ad u ud:ℝ→ℝ}{x xd:ℝ→LogX}(hx:∑i:Fin 3,x r i=0)
    (aJ:HasDerivAt a (ad r) r)(uJ:HasDerivAt u (ud r) r)(i:Fin 3)
    (xJ:∀r,HasDerivAt (fun t=>x t i) (xd r i) r)
    (xJ1:HasDerivAt (fun t=>xd t i) ddx r)
    (R:(fun ε=>originalScalarResidual L (warpAlong L a ε) (scaled u ε) (scaledLog x ε) r y i)=ᶠ[𝓝 0] fun _=>0):
    ddx+2*xd r i/ell L-scalarMass L*x r i=0:=by
  have E:=actual_family_scalar_linear hl hy hx aJ uJ i xJ xJ1
  have Z:=E.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq R)
  unfold scalarMass
  linear_combination Z
#print axioms actual_family_inner_linear
#print axioms actual_family_scalar_linear
#print axioms exact_family_enforces_breathing
#print axioms exact_family_enforces_scalar
end AdS5CFT4.Gauge.TwistedMagnetic.IR
