import AdS5CFT4.Moduli.GlobalKGChart
/-! Global Maxwell on the actual compact global AdS5 chart
x=sin²ρ, τ=t/L. The S³ unit frame and volume/inverse come from
the independently verified global pullback. Here the Maxwell rather
than scalar weights are measured from TWO inverse metric factors.
This is the source-unit vector zero-mode, with an overall 1/g₅²
irrelevant to its source-free equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalMaxwell
open Real Matrix Finset Set Filter
open scoped BigOperators Topology
open AdS5CFT4.Moduli.GlobalKG

def density (L x:ℝ)(F:Matrix (Fin 5) (Fin 5) ℝ):Matrix (Fin 5) (Fin 5) ℝ :=
    volume L x • (compactInverse L x * F * compactInverse L x)
def electricRadial (L x:ℝ):ℝ:=2*L*x^2
def electricAngular (L x:ℝ):ℝ:=L/(2*(1-x))
def magneticRadial (L x:ℝ):ℝ:=2*L*x
def magneticAngular (L x:ℝ):ℝ:=L/(2*x*(1-x))
theorem actual_raised_density (L x:ℝ)(F:Matrix (Fin 5) (Fin 5) ℝ)(i j:Fin 5):
    density L x F i j=volume L x*inverseDiag L x i*inverseDiag L x j*F i j:=by
  simp [density,compactInverse,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring
theorem actual_weights {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(F:Matrix (Fin 5) (Fin 5) ℝ)(a b:Fin 3):
    density L x F 0 1= -electricRadial L x*F 0 1 ∧
    density L x F 0 (Fin.natAdd 2 a)= -electricAngular L x*F 0 (Fin.natAdd 2 a) ∧
    density L x F 1 (Fin.natAdd 2 a)= magneticRadial L x*F 1 (Fin.natAdd 2 a) ∧
    density L x F (Fin.natAdd 2 a) (Fin.natAdd 2 b)=magneticAngular L x*F (Fin.natAdd 2 a) (Fin.natAdd 2 b):=by
  have A:volume L x*inverseDiag L x 0*inverseDiag L x 1= -electricRadial L x:=by
    norm_num [inverseDiag,volume,electricRadial]
    field_simp [lp.ne',xp.ne',(sub_pos.mpr xh).ne'] <;>ring
  have B:∀a:Fin 3,volume L x*inverseDiag L x 0*inverseDiag L x (Fin.natAdd 2 a)= -electricAngular L x:=by
    intro a
    fin_cases a <;>norm_num [inverseDiag,volume,electricAngular] <;>
      field_simp [lp.ne',xp.ne',(sub_pos.mpr xh).ne'] <;>ring
  have C:∀a:Fin 3,volume L x*inverseDiag L x 1*inverseDiag L x (Fin.natAdd 2 a)=magneticRadial L x:=by
    intro a
    fin_cases a <;>norm_num [inverseDiag,volume,magneticRadial] <;>
      field_simp [lp.ne',xp.ne',(sub_pos.mpr xh).ne'] <;>ring
  have D:∀a b:Fin 3,volume L x*inverseDiag L x (Fin.natAdd 2 a)*inverseDiag L x (Fin.natAdd 2 b)=magneticAngular L x:=by
    intro a b
    fin_cases a <;>fin_cases b <;>norm_num [inverseDiag,volume,magneticAngular] <;>
      field_simp [lp.ne',xp.ne',(sub_pos.mpr xh).ne'] <;>ring
  simp only [actual_raised_density,A,B,C,D, true_and]
theorem positive_weights {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    0<electricRadial L x∧0<electricAngular L x∧0<magneticRadial L x∧0<magneticAngular L x:=by
  unfold electricRadial electricAngular magneticRadial magneticAngular
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

/-- In the transverse mode A_a=ψ(x)e^{iωτ}Y_a, the lift uses
δY=0 and δdY=lamY, hence only the angular physical residual remains.
The coefficients here are the true raised densities. In the scalar
mode the gauge-invariant E_t,E_x and F_tx instead give the electric
charge Q=2L x²F_tx; the Gauss and constraint are Q′=lam b E_t
and iωQ=lam c E_x. These rows are independent of a radial gauge. -/
def vectorResidual (L ω lam:ℝ)(u:ℝ→ℝ)(x:ℝ):ℝ:=
    deriv (fun t=>magneticRadial L t*deriv u t) x+
      (electricAngular L x*ω^2-magneticAngular L x*lam)*u x

def scalarResidual (L ω lam:ℝ)(Q:ℝ→ℝ)(x:ℝ):ℝ:=
    deriv (fun t=>deriv Q t/electricAngular L t) x+
      (ω^2/magneticRadial L x-lam/electricRadial L x)*Q x
def vectorJet (ω lam x u d dd:ℝ):ℝ:=
    4*(1-x)*(x*dd+d)+(ω^2-lam/x)*u
def scalarJet (ω lam x u d dd:ℝ):ℝ:=
    4*x*((1-x)*dd-d)+(ω^2-lam/x)*u
theorem actual_vector_radial {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(ω lam:ℝ)
    {u:ℝ→ℝ}{d dd:ℝ}(h:HasDerivAt u d x)(hh:HasDerivAt (deriv u) dd x):
    vectorResidual L ω lam u x=L/(2*(1-x))*vectorJet ω lam x (u x) d dd:=by
  have a:HasDerivAt (magneticRadial L) (2*L) x:=by
    unfold magneticRadial
    simpa using (hasDerivAt_id x).const_mul (2*L)
  have E:deriv (fun t=>magneticRadial L t*deriv u t) x=2*L*d+2*L*x*dd:=by
    simpa [magneticRadial,h.deriv,Pi.mul_apply] using (a.fun_mul hh).deriv
  rw [vectorResidual,E]
  unfold vectorJet electricAngular magneticAngular
  field_simp [xp.ne',(sub_pos.mpr xh).ne'];ring
theorem actual_scalar_radial {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(ω lam:ℝ)
    {u:ℝ→ℝ}{d dd:ℝ}(h:HasDerivAt u d x)(hh:HasDerivAt (deriv u) dd x):
    scalarResidual L ω lam u x=1/(2*L*x)*scalarJet ω lam x (u x) d dd:=by
  have a:HasDerivAt (fun t:ℝ=>2*(1-t)/L) (-2/L) x:=by
    convert (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul 2).div_const L using 1 <;> first | rfl | (simp only [Pi.sub_apply,id_eq] <;>ring) | ring
  have b:HasDerivAt (fun t=>deriv u t/electricAngular L t)
      (dd*(2*(1-x)/L)+d*(-2/L)) x:=by
    have b0:HasDerivAt (fun t=>deriv u t*(2*(1-t)/L))
        (dd*(2*(1-x)/L)+d*(-2/L)) x:=by simpa [h.deriv,Pi.mul_apply] using hh.fun_mul a
    apply b0.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds xh] with t ht
    have ht1:t<1:=ht
    unfold electricAngular
    field_simp [lp.ne',(sub_pos.mpr ht1).ne'] <;>ring
  rw [scalarResidual,b.deriv]
  unfold scalarJet electricRadial magneticRadial
  field_simp [lp.ne',xp.ne'];ring
#print axioms actual_raised_density
#print axioms actual_weights
#print axioms actual_vector_radial
#print axioms actual_scalar_radial
end AdS5CFT4.Gauge.GlobalMaxwell
