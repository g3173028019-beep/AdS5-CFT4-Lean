import Mathlib.Tactic
/-! Actual selected traceless extrinsic-curvature deformation of
the Euclidean hyperbolic AdS5 black hole (L=1). Coordinates
(r,τ,ρ,y₁,y₂), metric diag(f⁻¹, f, r²/ρ²,
(r²/ρ²)e^{2S}, (r²/ρ²)e^{-2S}).
The opposite diagonal deformation sources the traceless
K_{11}=−K_{22} mode in arXiv:1607.07418 Eq.(3.1);
full higher-order shape backreaction is outside this sector.
As in the existing ShearGeometry, original normalized Ricci
rows are evaluated from actual coordinate Christoffel jets,
not assigned an ODE. Here the base metric is not conformally flat. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Matrix Finset
abbrev I:=Fin 5
structure Jet where
  r : ℝ
  rho : ℝ
  f : ℝ
  fr : ℝ
  frr : ℝ
  b : ℝ
  sr : ℝ
  st : ℝ
  su : ℝ
  srr : ℝ
  stt : ℝ
  suu : ℝ

def g(P:Jet):I→ℝ:=![P.f⁻¹,P.f,P.r^2/P.rho^2,P.r^2/P.rho^2*P.b,P.r^2/P.rho^2/P.b]
/-- D_{ki}=∂_k log√g_ii. -/
def D(P:Jet)(k i:I):ℝ:=
  (![![ -P.fr/(2*P.f), P.fr/(2*P.f),1/P.r,1/P.r+P.sr,1/P.r-P.sr],
     ![0,0,0,P.st,-P.st],
     ![0,0,-1/P.rho,-1/P.rho+P.su,-1/P.rho-P.su],
     0,0]:I→I→ℝ) k i
def DD(P:Jet)(k i:I):ℝ:=
  let a:=P.frr/(2*P.f)-P.fr^2/(2*P.f^2)
  (![![-a,a,-1/P.r^2,-1/P.r^2+P.srr,-1/P.r^2-P.srr],
     ![0,0,0,P.stt,-P.stt],
     ![0,0,1/P.rho^2,1/P.rho^2+P.suu,1/P.rho^2-P.suu],
     0,0]:I→I→ℝ) k i
def gamma(P:Jet)(i j k:I):ℝ:=
  (if i=k then D P j i else 0)+(if i=j then D P k i else 0)-
      (if j=k then g P j/g P i*D P i j else 0)
def dGammaDiag(P:Jet)(i j:I):ℝ:=
  (if i=j then 2*DD P i i else 0)-
      (g P j/g P i)*(DD P i j+2*(D P i j-D P i i)*D P i j)
def ric(P:Jet)(j:I):ℝ:=
  (∑i:I,(dGammaDiag P i j-DD P j i))+
    ∑i:I,∑k:I,(gamma P i j j*gamma P k i k-gamma P k j i*gamma P i j k)
def mixedRic(P:Jet)(j:I):ℝ:=ric P j/g P j
def shearOp(P:Jet):ℝ:=
  P.f*P.srr+(P.fr+3*P.f/P.r)*P.sr+P.stt/P.f+
      P.rho^2/P.r^2*(P.suu-P.su/P.rho)
/-- Difference of the actual normalized Einstein rows. The
cosmological term cancels identically in mixed components. -/
theorem actual_traceless_ricci(P:Jet)(hr:0<P.r)(hu:0<P.rho)(hf:0<P.f)(hb:0<P.b):
    mixedRic P 3-mixedRic P 4= -2*shearOp P:=by
  norm_num [mixedRic,ric,gamma,dGammaDiag,g,D,DD,shearOp,Fin.sum_univ_five]
  field_simp [hr.ne',hu.ne',hf.ne',hb.ne']
  ring

/-- Local shape S=k(r)ρ cos τ, with actual radial value and first
two ordinary derivatives supplied. -/
def shapeJet(r ρ f fr frr k kd kdd τ amp:ℝ):Jet:=
  ⟨r,ρ,f,fr,frr,Real.exp (2*amp*k*ρ*Real.cos τ),
   amp*kd*ρ*Real.cos τ,-amp*k*ρ*Real.sin τ,amp*k*Real.cos τ,
   amp*kdd*ρ*Real.cos τ,-amp*k*ρ*Real.cos τ,0⟩
def sourceOp(r f fr k kd kdd:ℝ):ℝ:=
  f*kdd+(fr+3*f/r)*kd-(1/f+1/r^2)*k
theorem true_shape_row {r ρ f:ℝ}(hr:0<r)(hu:0<ρ)(hf:0<f)(fr frr k kd kdd τ amp:ℝ):
    mixedRic (shapeJet r ρ f fr frr k kd kdd τ amp) 3-
      mixedRic (shapeJet r ρ f fr frr k kd kdd τ amp) 4=
      -2*amp*ρ*Real.cos τ*sourceOp r f fr k kd kdd:=by
  rw [actual_traceless_ricci _ hr hu hf (Real.exp_pos _)]
  simp [shapeJet,shearOp,sourceOp]
  field_simp [hr.ne',hu.ne',hf.ne']
  ring
#print axioms actual_traceless_ricci
#print axioms true_shape_row
end AdS5CFT4.Gauge.RenyiDisplacement
