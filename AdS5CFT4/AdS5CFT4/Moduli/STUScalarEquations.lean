import AdS5CFT4.Moduli.STURadialEquations
/-! All THREE constrained canonical Cartan scalar equations of STU.
The log scalars sum exactly to zero. Their physical radial divergence
is projected to that tangent space; this is required even when the
equal-charge branch has constant scalars. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Filter Set
open scoped Topology BigOperators
theorem true_X_constraint {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    lX Q 0 r+lX Q 1 r+lX Q 2 r=0:=by
  have e:log (P Q r)=log (B Q r 0)+log (B Q r 1)+log (B Q r 2):=by
    unfold P
    rw [log_mul (mul_ne_zero (Bpos rp qp 0).ne' (Bpos rp qp 1).ne') (Bpos rp qp 2).ne',
      log_mul (Bpos rp qp 0).ne' (Bpos rp qp 1).ne']
  unfold lX
  linarith
theorem true_X_velocity (Q:Charge)(r:ℝ):XD Q 0 r+XD Q 1 r+XD Q 2 r=0:=by unfold XD c;ring
def scalarFlux(Q:Charge)(M L:ℝ)(i:Fin 3)(r:ℝ):ℝ:=
  exp (U Q M L r-V Q M L r+3*W Q L r)*deriv (lX Q i) r
def scalarLaplacian(Q:Charge)(M L r:ℝ)(i:Fin 3):ℝ:=
  deriv (scalarFlux Q M L i) r / volume (U Q M L r) (V Q M L r) (W Q L r)
theorem actual_scalar_divergence {Q:Charge}{L M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(i:Fin 3):
    scalarLaplacian Q M L r i=exp (-2*V Q M L r)*
      (XDD Q i r+(UD Q M r-VD Q M r+3*WD Q r)*XD Q i r):=by
  have e:(scalarFlux Q M L i)=ᶠ[𝓝 r](fun z=>exp (U Q M L z-V Q M L z+3*W Q L z)*XD Q i z):=
    (eventually_gt_nhds rp).mono (fun z zp=>by rw [scalarFlux,(X_jet zp qp i).deriv])
  have d:=(((U_jet (L:=L) rp qp dp).sub (V_jet (L:=L) rp qp dp)).add
    ((W_jet (L:=L) rp qp).const_mul 3)).exp
  have dd:HasDerivAt (fun z=>exp (U Q M L z-V Q M L z+3*W Q L z)*XD Q i z)
      ((UD Q M r-VD Q M r+3*WD Q r)*exp (U Q M L r-V Q M L r+3*W Q L r)*XD Q i r+
        exp (U Q M L r-V Q M L r+3*W Q L r)*XDD Q i r) r:=by
    apply (d.fun_mul (XD_jet rp qp i)).congr_deriv
    simp only [Pi.add_apply,Pi.sub_apply];ring
  unfold scalarLaplacian
  rw [e.deriv_eq,dd.deriv,volume]
  have eq:exp (U Q M L r-V Q M L r+3*W Q L r)=
      exp (-2*V Q M L r)*exp (U Q M L r+V Q M L r+3*W Q L r):=by rw [←exp_add];congr 1;ring
  rw [eq]
  field_simp [(exp_pos _).ne'] <;>ring
theorem scalar_radial_source {Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(i:Fin 3):
    XDD Q i r+(UD Q M r-VD Q M r+3*WD Q r)*XD Q i r =
      4*r^2/D Q M r*(M*(Q i*w Q r i^2-qs Q r/3)+(B Q r i-bsum Q r/3)):=by
  have h:∀i:Fin 3,i=0∨i=1∨i=2:=by decide
  rcases h i with h0|h1|h2 <;>subst i <;>
    unfold XDD UD VD WD XD Z DD c c2 qs bsum w <;>
    field_simp [rp.ne',dp.ne',(Bpos rp qp 0).ne',(Bpos rp qp 1).ne',(Bpos rp qp 2).ne'] <;>
    unfold D P B <;>ring
def scalarForce(Q:Charge)(M L r:ℝ)(i:Fin 3):ℝ:=eScaled Q M L r i+4*pScaled Q M L r i
def meanForce(Q:Charge)(M L r:ℝ):ℝ:=(scalarForce Q M L r 0+scalarForce Q M L r 1+scalarForce Q M L r 2)/3
theorem true_scalar_EOM {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(mp:0≤M)(i:Fin 3):
    scalarLaplacian Q M L r i=exp (-2*V Q M L r)*(scalarForce Q M L r i-meanForce Q M L r):=by
  rw [actual_scalar_divergence rp qp dp,scalar_radial_source rp qp dp]
  unfold meanForce scalarForce
  simp_rw [measured_eScaled lp rp qp dp mp,measured_pScaled lp rp qp dp]
  unfold qs bsum
  ring
#print axioms true_X_constraint
#print axioms actual_scalar_divergence
#print axioms scalar_radial_source
#print axioms true_scalar_EOM
end AdS5CFT4.Moduli.STU
