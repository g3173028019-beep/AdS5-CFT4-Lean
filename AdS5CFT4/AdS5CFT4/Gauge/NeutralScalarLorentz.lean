import AdS5CFT4.Gauge.ChaosKruskal
import Mathlib.LinearAlgebra.Matrix.Block
/-! Neutral planar AdS5 black-D3 scalar, in true dimensionless
areal and static coordinates (L=H=1 after the usual scaling;
μ=m²L², q=−iωL²/H and k=k_phys L²/H).
The original static metric and the actual separated scalar
spacetime derivatives give the radial state equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.NeutralScalar
open Real Complex Matrix Filter
open scoped Matrix ComplexConjugate
def F(r:ℝ):ℝ:=r^2-1/r^2
def P(r:ℝ):ℝ:=r^3*F r
def W(r:ℝ):ℝ:=r^3/F r
def pot(μ k r:ℝ):ℝ:=μ*r^3+k^2*r
theorem F_positive {r:ℝ}(hr:1<r):0<F r:=by
  have R:0<r:=by linarith
  have S:1<r^2:=by nlinarith [mul_pos (sub_pos.mpr hr) R]
  unfold F
  rw [sub_pos]
  exact (div_lt_iff₀ (sq_pos_of_pos R)).2 (by nlinarith [mul_pos (sub_pos.mpr S) (sq_pos_of_pos R)])
theorem P_pos {r:ℝ}(hr:1<r):0<P r:=by unfold P;positivity [F_positive hr,show 0<r by linarith]
theorem W_pos {r:ℝ}(hr:1<r):0<W r:=by unfold W;positivity [F_positive hr,show 0<r by linarith]
theorem F_jet {r:ℝ}(hr:0<r):HasDerivAt F (2*r+2/r^3) r:=by
  have A:=hasDerivAt_pow 2 r
  have B:HasDerivAt (fun r:ℝ=>1/r^2) (-2/r^3) r:=by
    apply ((hasDerivAt_const r (1:ℝ)).div A (pow_ne_zero _ hr.ne')).congr_deriv
    norm_num
    field_simp [hr.ne'] <;>ring
  convert A.sub B using 1
  · rfl
  · norm_num;ring
def metric(r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal ![-F r,1/F r,r^2,r^2,r^2]
def inverse(r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal ![-1/F r,F r,1/r^2,1/r^2,1/r^2]
theorem actual_inverse {r:ℝ}(hr:1<r):metric r*inverse r=1:=by
  unfold metric inverse
  rw [diagonal_mul_diagonal]
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [diagonal,Matrix.one_apply,(F_positive hr).ne',show r≠0 by linarith] <;>field_simp [(F_positive hr).ne',show r≠0 by linarith] <;>ring
theorem actual_density {r:ℝ}(hr:1<r):sqrt (-(metric r).det)=r^3:=by
  unfold metric
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ,(F_positive hr).ne']
  have rz:0≤r:=by linarith
  rw [show r^2*(r^2*r^2)=(r^3)^2 by ring,Real.sqrt_sq (pow_nonneg rz _)]
def timePhase(q:ℂ)(t:ℝ):ℂ:=exp (q*(t:ℂ))
def spacePhase(k x:ℝ):ℂ:=exp (I*(k:ℂ)*(x:ℂ))
theorem time_jet(q:ℂ)(t:ℝ):HasDerivAt (timePhase q) (q*timePhase q t) t:=by
  have R:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
  apply ((R.const_mul q).cexp).congr_deriv
  simp [timePhase,mul_comm]
theorem space_jet(k x:ℝ):HasDerivAt (spacePhase k) (I*(k:ℂ)*spacePhase k x) x:=time_jet (I*(k:ℂ)) x
structure Mode(μ k:ℝ)(q:ℂ) where
  u : ℝ→ℂ
  p : ℝ→ℂ
  Du : ∀r,1<r→HasDerivAt u (p r/(P r:ℂ)) r
  Dp : ∀r,1<r→HasDerivAt p ((((pot μ k r:ℝ):ℂ)+q^2*(W r:ℂ))*u r) r
/-- Literal densitized divergence in the nonzero time, radial and
one spatial slot of the original static metric. Mode parameter q
is complex. The actual Fourier derivative is not a λ ansatz for
the radial mass. -/
theorem actual_KG {μ k:ℝ}{q:ℂ}(M:Mode μ k q){r:ℝ}(hr:1<r)(t x:ℝ):
    let ψ:=timePhase q t*spacePhase k x*M.u r
    HasDerivAt (fun t=>((r^3:ℝ):ℂ)*inverse r 0 0*q*timePhase q t*spacePhase k x*M.u r)
       (-(W r:ℂ)*q^2*ψ) t ∧
    HasDerivAt (fun x=>((r^3:ℝ):ℂ)*inverse r 2 2*(I*(k:ℂ))*timePhase q t*spacePhase k x*M.u r)
       (-(r:ℂ)*(k:ℂ)^2*ψ) x ∧
    HasDerivAt (fun r=>timePhase q t*spacePhase k x*M.p r)
       (((μ:ℂ)*(r:ℂ)^3+(r:ℂ)*(k:ℂ)^2+(W r:ℂ)*q^2)*ψ) r:=by
  dsimp
  refine ⟨?_,?_,?_⟩
  · apply ((((time_jet q t).const_mul (((r^3:ℝ):ℂ)*(inverse r 0 0:ℂ)*q)).mul_const (spacePhase k x)).mul_const (M.u r)).congr_deriv
    simp [inverse,W]
    push_cast
    ring
  · apply (((space_jet k x).const_mul (((r^3:ℝ):ℂ)*(inverse r 2 2:ℂ)*(I*(k:ℂ))*timePhase q t)).mul_const (M.u r)).congr_deriv
    simp [inverse]
    push_cast

    field_simp [show (r:ℂ)≠0 from Complex.ofReal_ne_zero.mpr (by linarith)]
    ring_nf
    simp [Complex.I_sq]
  · apply ((M.Dp r hr).const_mul (timePhase q t*spacePhase k x)).congr_deriv
    unfold pot
    push_cast
    ring
#print axioms actual_inverse
#print axioms actual_density
#print axioms actual_KG
end AdS5CFT4.Gauge.NeutralScalar
