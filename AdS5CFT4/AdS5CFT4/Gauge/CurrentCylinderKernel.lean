import AdS5CFT4.Gauge.GlobalMaxwellChargeResidue
import AdS5CFT4.Protected.GlobalCylinderZonalKG
/-! Actual conformal current tensor on the boundary cylinder,
selected charge-charge component. For the Euclidean vector
2pt input C_J I_{μν}(x−y)/|x−y|⁶, radial frame components have
the Weyl factor r³ (dimension three). The positive-frequency
Lorentzian charge has reflection sign minus in Euclidean time.
This is distinct from a scalar Δ=3 kernel. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder
open Real Filter Set Finset
open scoped Topology BigOperators
abbrev V:=Fin 4→ℝ
def dot(a b:V):ℝ:=∑i,a i*b i
def e0:V:=![1,0,0,0]
def direction(θ:ℝ):V:=![cos θ,sin θ,0,0]
def separation(r θ:ℝ):V:=fun i=>r*direction θ i-e0 i
def inversion(r θ:ℝ)(i j:Fin 4):ℝ:=
    (if i=j then 1 else 0)-2*separation r θ i*separation r θ j/dot (separation r θ) (separation r θ)
def flatCharge(C r θ:ℝ):ℝ:=
    -C*r^3*(∑i,∑j,direction θ i*inversion r θ i j*e0 j)/
      dot (separation r θ) (separation r θ)^3
def D(c θ:ℝ):ℝ:=c-cos θ
def density(C c θ:ℝ):ℝ:=C*(c*cos θ-1)/(8*(D c θ)^4)
def primitive(c θ:ℝ):ℝ:=1/(D c θ)^2

theorem physical_sep(r θ:ℝ):dot (separation r θ) (separation r θ)=r^2+1-2*r*cos θ:=by
  simp [dot,separation,direction,e0,Fin.sum_univ_succ]
  nlinarith [congrArg (fun x:ℝ=>r^2*x) (sin_sq_add_cos_sq θ)]

theorem actual_contraction(r θ:ℝ)(h:r^2+1-2*r*cos θ≠0):
    (∑i,∑j,direction θ i*inversion r θ i j*e0 j)=
      (2*r-(r^2+1)*cos θ)/(r^2+1-2*r*cos θ):=by
  unfold inversion
  simp only [physical_sep]
  generalize hD:r^2+1-2*r*cos θ=W at h ⊢
  norm_num [Fin.sum_univ_four,direction,e0,separation]
  field_simp [h]
  rw [←hD]
  linear_combination (-2*r*(r*cos θ-1))*(sin_sq_add_cos_sq θ)

theorem physical_density {s:ℝ}(sp:0<s)(C θ:ℝ):
    flatCharge C (exp s) θ=density C (cosh s) θ:=by
  have ep:0<exp s:=exp_pos _
  have cp:1<cosh s:=by
    rw [cosh_eq]
    have E:1<exp s:=by simpa using exp_lt_exp.mpr sp
    rw [exp_neg]
    have P:0<(exp s-1)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr E.ne')
    have K:((exp s-1)^2)/(2*exp s)>0:=div_pos P (by positivity)
    field_simp [ep.ne'] at K ⊢
    nlinarith
  have d:0<D (cosh s) θ:=sub_pos.mpr ((cos_le_one θ).trans_lt cp)
  have E:exp s^2+1-2*exp s*cos θ=2*exp s*D (cosh s) θ:=by
    rw [D,cosh_eq,exp_neg]
    field_simp [ep.ne'] <;>ring
  have h:exp s^2+1-2*exp s*cos θ≠0:=by rw [E];positivity
  unfold flatCharge density
  rw [actual_contraction _ _ h,physical_sep,E]
  have H:2*exp s*cosh s=exp s^2+1:=by rw [cosh_eq,exp_neg];field_simp [ep.ne'] <;>ring
  rw [←H]
  field_simp [ep.ne',d.ne'] <;>ring

lemma D_pos {c:ℝ}(cp:1<c)(θ:ℝ):0<D c θ:=sub_pos.mpr ((cos_le_one θ).trans_lt cp)

def primFlux(c θ:ℝ):ℝ:= -2*(sin θ)^3/(D c θ)^3
theorem primitive_derivative {c:ℝ}(cp:1<c)(θ:ℝ):
    HasDerivAt (primitive c) (-2*sin θ/(D c θ)^3) θ:=by
  have A:HasDerivAt (D c) (sin θ) θ:=by
    convert (hasDerivAt_const θ c).sub (hasDerivAt_cos θ) using 1 <;> first | rfl | simp
  have B: D c θ≠0:=(D_pos cp θ).ne'
  have H:HasDerivAt (fun t=>1/(D c t)^2) (-2*sin θ/(D c θ)^3) θ:=by
    convert (hasDerivAt_const θ (1:ℝ)).div (A.pow 2) (pow_ne_zero _ B) using 1
    simp only [Pi.pow_apply]
    field_simp [B] <;>ring
  exact H

theorem literal_prim_flux {c:ℝ}(cp:1<c)(θ:ℝ):
    sin θ^2*deriv (primitive c) θ=primFlux c θ:=by
  rw [(primitive_derivative cp θ).deriv,primFlux]
  ring
theorem primFlux_derivative {c:ℝ}(cp:1<c)(θ:ℝ):
    HasDerivAt (primFlux c) (6*sin θ^2*(1-c*cos θ)/(D c θ)^4) θ:=by
  have A:HasDerivAt (D c) (sin θ) θ:=by
    convert (hasDerivAt_const θ c).sub (hasDerivAt_cos θ) using 1 <;> first | rfl | simp
  have H:=(((hasDerivAt_sin θ).pow 3).const_mul (-2)).div (A.pow 3)
      (pow_ne_zero _ (D_pos cp θ).ne')
  convert H using 1
  · funext t
    simp [primFlux,Pi.pow_apply,Pi.div_apply]
  · simp only [Pi.pow_apply]
    have d:D c θ≠0:=(D_pos cp θ).ne'
    field_simp [d]
    unfold D
    have T:=sin_sq_add_cos_sq θ
    linear_combination (-6*(Real.sin θ)^2*(c-Real.cos θ)^2)*T

theorem actual_density_laplacian {c:ℝ}(cp:1<c)(C θ:ℝ):
    sin θ^2*density C c θ= -C/48*deriv (fun t=>sin t^2*deriv (primitive c) t) θ:=by
  rw [funext (literal_prim_flux cp),(primFlux_derivative cp θ).deriv]
  unfold density
  ring

#print axioms physical_density
#print axioms actual_density_laplacian
end AdS5CFT4.Gauge.CurrentCylinder
