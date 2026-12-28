import AdS5CFT4.Moduli.D3BIonTransverseDet
/-! Literal induced flat D3 metric with two independent orthogonal
transverse scalar directions, plus the magnetic/electric two-form.
The chosen Y has no linear metric perturbation even away from the
BPS relation; neither the original density nor its electric
response can have a linear Y source if differentiable. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.Transverse
open Matrix Real
open scoped Matrix

def etaLocal:Mat:=fromBlocks !![-1,0;0,1] 0 0 1
def spikeGrad(p:ℝ):Tang:=Sum.elim ![0,p] (fun _=>0)
def backgroundTwoForm(b d:ℝ):Mat:=fromBlocks !![0,d;-d,0] 0 0 !![0,b;-b,0]
def actualInduced(p ε:ℝ)(w:Tang):Mat:=
    etaLocal+Matrix.vecMulVec (spikeGrad p) (spikeGrad p)+Matrix.vecMulVec (fun i=>ε*w i) (fun i=>ε*w i)

theorem literal_orthogonal_embedding(p b d ε:ℝ)(w:Tang):
    actualInduced p ε w+backgroundTwoForm b d=transverseMatrix p b d ε w:=by
  ext i j
  cases i <;>cases j <;>rename_i i j <;>fin_cases i <;>fin_cases j <;>
    norm_num [actualInduced,backgroundTwoForm,etaLocal,spikeGrad,transverseMatrix,bpsBase,radialMatrix,
      Matrix.fromBlocks,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] <;>ring

theorem bps_electric_readback {p b d:ℝ}(h:p^2=b^2+d^2):electricFrom 1 p b d=d:=by
  unfold electricFrom spatial total
  rw [h]
  norm_num
  field_simp [show sqrt (1+(b^2+d^2))≠0 by positivity]

theorem actual_spike_electric_embedding {r:ℝ}(rp:0<r)(b d:ℝ):
    radialMatrix 1 (deriv (spike (chargeNorm b d) 0) r) (fluxField b r)
      (electricFrom 1 (deriv (spike (chargeNorm b d) 0) r) (fluxField b r) (fluxField d r))=
      bpsBase (chargeNorm b d/r^2) (fluxField b r) (fluxField d r):=by
  rw [(spike_jet rp _ _).deriv]
  have h:(chargeNorm b d/r^2)^2=(fluxField b r)^2+(fluxField d r)^2:=by
    unfold fluxField;rw [div_pow,chargeNorm_sq];ring
  rw [bps_electric_readback h,bpsBase]

theorem transverse_even(T p b d ε:ℝ)(w:Tang):transverseLag T p b d (-ε) w=transverseLag T p b d ε w:=by
  unfold transverseLag transverseMatrix
  rw [neg_sq]

theorem electric_response_even(T p b d ε:ℝ)(w:Tang):
    deriv (fun e=>transverseLag T p b e (-ε) w) d=
      deriv (fun e=>transverseLag T p b e ε w) d:=by
  congr 1;funext e;exact transverse_even T p b e ε w

theorem even_zero_derivative {f:ℝ→ℝ}{a:ℝ}(even:∀ε,f (-ε)=f ε)(h:HasDerivAt f a 0):a=0:=by
  have H:=h.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have eq:(fun ε=>f (-ε))=f:=funext even
  change HasDerivAt (fun ε=>f (-ε)) (a*(-1)) 0 at H
  rw [eq] at H
  linarith [h.unique H]

theorem no_linear_electric_source(T p b d:ℝ)(w:Tang){a:ℝ}
    (h:HasDerivAt (fun ε=>deriv (fun e=>transverseLag T p b e ε w) d) a 0):a=0:=
  even_zero_derivative (electric_response_even T p b d · w) h
#print axioms literal_orthogonal_embedding
#print axioms actual_spike_electric_embedding
#print axioms no_linear_electric_source
end AdS5CFT4.Moduli.D3BIon.Transverse
