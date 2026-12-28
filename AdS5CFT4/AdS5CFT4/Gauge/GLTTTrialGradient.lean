import AdS5CFT4.Gauge.GLTTTrialTensor
/-! Literal metric contraction of the mixed-index tensor's real
covariant derivative. All three inverse-metric weights are kept,
rather than assigning a norm in an unrelated coordinate frame. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTT
open Real
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
def gDiag(u f:ℝ):Ix→ℝ
  | v=>f
  | r=>f⁻¹
  | x _=>u^2

theorem original_metric(f:ℝ→ℝ)(u:ℝ)(i:Ix):eDiag f u i=gDiag u (f u) i:=by cases i <;>rfl

def gradNorm(f:ℝ→ℝ)(H u:ℝ):ℝ:=
  sum5 (fun c=>sum5 (fun a=>sum5 (fun b=>
    eDiag f u a/(eDiag f u b*eDiag f u c)*(nabla f H u c a b)^2)))
def gradNormAlg(u f d p pd:ℝ):ℝ:=
  sum5 (fun c=>sum5 (fun a=>sum5 (fun b=>
    gDiag u f a/(gDiag u f b*gDiag u f c)*(nablaAlg u f d p pd c a b)^2)))

theorem algebra_gradient(u f d p pd:ℝ)(up:0<u)(fp:0<f):
    gradNormAlg u f d p pd=f*(10/3*pd^2+50/3*p^2/u^2):=by
  unfold gradNormAlg
  norm_num [sum5,Fin.sum_univ_three,gDiag,nablaAlg,staticSym,eig,
    AdS4CFT3.OneLoop.Frame.eps]
  field_simp [fp.ne',up.ne'];ring

theorem actual_gradient {f:ℝ→ℝ}{u d:ℝ}(up:0<u)(fp:0<f u)(F:HasDerivAt f d u)(H:ℝ):
    gradNorm f H u=100*f u*(psi H u)^2/u^2:=by
  unfold gradNorm
  simp_rw [actual_nabla up fp F,original_metric]
  change gradNormAlg u (f u) d (psi H u) (jet H u)=_
  rw [algebra_gradient _ _ _ _ _ up fp]
  unfold jet
  field_simp [up.ne'];ring

#print axioms actual_gradient
end AdS5CFT4.Gauge.GLTT
