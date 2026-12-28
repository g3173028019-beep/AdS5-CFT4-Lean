import AdS5CFT4.Moduli.D3CausalCurve
import Mathlib.Analysis.Calculus.MeanValue

/-! Genuine affine worldline action of the original D3 throat
AdS5×S5 product metric. Derive the four cyclic momenta and radial
position/velocity derivatives of its actual quadratic geodesic
Lagrangian, before imposing the Euler-Lagrange equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.Causal
open Real Set Filter Finset
open scoped BigOperators Topology

def sign(μ:Fin 4):ℝ:=if μ=0 then -1 else 1
def basis(μ:Fin 4):FourTangent:=fun i=>if i=μ then 1 else 0
def geoLag(L z:ℝ)(v:FourTangent)(dz:ℝ)(u:D3Transverse):ℝ:=
    productThroatMetric L z v v dz dz u u/2
def cyclicMomentum(L z:ℝ)(v:FourTangent)(μ:Fin 4):ℝ:=
    L^2/z^2*sign μ*v μ
def radialMomentum(L z dz:ℝ):ℝ:=L^2/z^2*dz

theorem minkowski_perturb(v:FourTangent)(μ:Fin 4)(s:ℝ):
    minkowski4 (v+s • basis μ) (v+s • basis μ)=
      minkowski4 v v+sign μ*(2*s*v μ+s^2):=by
  have E(i:Fin 4):sign i*(v+s • basis μ) i*(v+s • basis μ) i=
      sign i*v i*v i+(if i=μ then sign μ*(2*s*v μ+s^2) else 0):=by
    by_cases h:i=μ
    · subst i
      simp [basis,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    · simp [basis,h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change (∑i:Fin 4,sign i*(v+s • basis μ) i*(v+s • basis μ) i)=_
  simp_rw [E,sum_add_distrib]
  simp [minkowski4,sign]

theorem velocity_lag_exact(L z:ℝ)(v:FourTangent)(dz:ℝ)(u:D3Transverse)(μ:Fin 4)(s:ℝ):
    geoLag L z (v+s • basis μ) dz u=
      geoLag L z v dz u+s*cyclicMomentum L z v μ+
        s^2*(L^2/z^2)*sign μ/2:=by
  rw [geoLag,productThroatMetric,minkowski_perturb,geoLag,productThroatMetric,cyclicMomentum]
  ring

theorem actual_cyclic_momentum(L z:ℝ)(v:FourTangent)(dz:ℝ)(u:D3Transverse)(μ:Fin 4):
    HasDerivAt (fun s:ℝ=>geoLag L z (v+s • basis μ) dz u) (cyclicMomentum L z v μ) 0:=by
  have E:(fun s:ℝ=>geoLag L z (v+s • basis μ) dz u)=
      (fun s:ℝ=>geoLag L z v dz u+s*cyclicMomentum L z v μ+s^2*(L^2/z^2)*sign μ/2):=
    funext (velocity_lag_exact L z v dz u μ)
  rw [E]
  have H:=((hasDerivAt_id (0:ℝ)).const_mul (cyclicMomentum L z v μ)).const_add (geoLag L z v dz u)
  have J:=(((hasDerivAt_id (0:ℝ)).fun_pow 2).const_mul (L^2/z^2)).mul_const (sign μ/2)
  convert H.fun_add J using 1
  · funext s;simp only [id_eq];ring
  · norm_num

theorem actual_radial_momentum(L z:ℝ)(v:FourTangent)(dz:ℝ)(u:D3Transverse):
    HasDerivAt (fun s:ℝ=>geoLag L z v (dz+s) u) (radialMomentum L z dz) 0:=by
  have E:(fun s:ℝ=>geoLag L z v (dz+s) u)=
      (fun s:ℝ=>geoLag L z v dz u+s*radialMomentum L z dz+s^2*(L^2/z^2)/2):=by
    funext s;unfold geoLag productThroatMetric radialMomentum;ring
  rw [E]
  have H:=((hasDerivAt_id (0:ℝ)).const_mul (radialMomentum L z dz)).const_add (geoLag L z v dz u)
  have J:=(((hasDerivAt_id (0:ℝ)).fun_pow 2).const_mul (L^2/z^2)).div_const 2
  convert H.fun_add J using 1
  · funext s;simp only [id_eq];ring
  · norm_num

theorem actual_radial_lag_gradient(L:ℝ){z:ℝ}(zp:0<z)(v:FourTangent)(dz:ℝ)(u:D3Transverse):
    HasDerivAt (fun r:ℝ=>geoLag L r v dz u)
      (-(L^2/z^3)*(minkowski4 v v+dz^2)) z:=by
  have C:HasDerivAt (fun r:ℝ=>L^2/r^2) (-(2*L^2/z^3)) z:=by
    have P:=(hasDerivAt_const z (L^2)).div ((hasDerivAt_id z).fun_pow 2) (pow_ne_zero 2 zp.ne')
    apply P.congr_deriv;simp only [id_eq];field_simp;ring
  have H:=((C.mul_const (minkowski4 v v+dz*dz)).add_const (L^2*inner ℝ u u)).div_const 2
  convert H using 1
  · funext r;unfold geoLag productThroatMetric;ring
  · ring

theorem deriv_zero_constant {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {S:Set ℝ}(O:IsOpen S)(C:IsPreconnected S)(f:ℝ→E)
    (hf:∀s∈S,HasDerivAt f 0 s){s₀:ℝ}(h₀:s₀∈S):
    EqOn f (fun _=>f s₀) S:=
  O.eqOn_of_deriv_eq C (fun s hs=>(hf s hs).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun s hs=>by rw [(hf s hs).deriv,deriv_const]) h₀ rfl

/-- Actual variational geodesic momenta in the four ignorable
coordinates. The Euler-Lagrange stationarity of these coordinates is
the given physical geodesic input, and the ensuing constancy follows
as an ordinary derivative consequence on any connected open interval. -/
theorem cyclicEL_conserved {S:Set ℝ}(O:IsOpen S)(C:IsPreconnected S)
    (L:ℝ)(z:ℝ→ℝ)(v:ℝ→FourTangent)
    (EL:∀μ s,s∈S→HasDerivAt (fun s=>cyclicMomentum L (z s) (v s) μ) 0 s)
    {s₀:ℝ}(h₀:s₀∈S):
    ∀μ,EqOn (fun s=>cyclicMomentum L (z s) (v s) μ)
      (fun _=>cyclicMomentum L (z s₀) (v s₀) μ) S:=by
  intro μ
  exact deriv_zero_constant O C _ (EL μ) h₀

#print axioms actual_cyclic_momentum
#print axioms actual_radial_momentum
#print axioms actual_radial_lag_gradient
#print axioms cyclicEL_conserved
end AdS5CFT4.Moduli.Causal
