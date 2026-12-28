import AdS5CFT4.Gauge.SphereShapeGram
import AdS5CFT4.SUSY.RChannelLegendreNorm
/-! Independent actual S² axisymmetric spherical harmonics in
x=(1−cos θ)/2 and φ; reuse the genuine shifted Legendre polynomial
mathematics from the R-channel, not an SO(6) physical identification.
The two actual embedding tangents yield metric diag(1/[x(1−x)],
4x(1−x)) and area density 2. Angular integration of a zonal profile
is therefore 4π∫₀¹. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape.Angular
open Real Matrix Finset Polynomial Set AdS5CFT4.SUSY.RChannel
open scoped BigOperators
def rad(x:ℝ):ℝ:=sqrt (x*(1-x))
def embed(x φ:ℝ):Fin 3→ℝ:=![2*rad x*cos φ,2*rad x*sin φ,1-2*x]
def tx(x φ:ℝ):Fin 3→ℝ:=
    ![(1-2*x)/rad x*cos φ,(1-2*x)/rad x*sin φ,-2]
def ty(x φ:ℝ):Fin 3→ℝ:=![-2*rad x*sin φ,2*rad x*cos φ,0]
lemma s_pos {x:ℝ}(hx:0<x)(h1:x<1):0<rad x:=sqrt_pos.mpr (mul_pos hx (sub_pos.mpr h1))
lemma s_sq {x:ℝ}(hx:0<x)(h1:x<1):rad x^2=x*(1-x):=sq_sqrt (mul_nonneg hx.le (sub_nonneg.mpr h1.le))
lemma s_jet {x:ℝ}(hx:0<x)(h1:x<1):HasDerivAt rad ((1-2*x)/(2*rad x)) x:=by
  unfold rad
  apply (((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).sqrt (mul_pos hx (sub_pos.mpr h1)).ne').congr_deriv
  simp only [id_eq,Pi.mul_apply]
  ring
theorem actual_angular_tangents {x:ℝ}(hx:0<x)(h1:x<1)(φ:ℝ)(i:Fin 3):
    HasDerivAt (fun u=>embed u φ i) (tx x φ i) x ∧
    HasDerivAt (fun u=>embed x u i) (ty x φ i) φ:=by
  fin_cases i
  · change HasDerivAt (fun u=>2*rad u*cos φ) ((1-2*x)/rad x*cos φ) x ∧
      HasDerivAt (fun u=>2*rad x*cos u) (-2*rad x*sin φ) φ
    constructor
    · have D:=((s_jet hx h1).const_mul 2).mul_const (cos φ)
      apply D.congr_deriv
      ring
    · convert (hasDerivAt_cos φ).const_mul (2*rad x) using 1 <;>ring
  · change HasDerivAt (fun u=>2*rad u*sin φ) ((1-2*x)/rad x*sin φ) x ∧
      HasDerivAt (fun u=>2*rad x*sin u) (2*rad x*cos φ) φ
    constructor
    · have D:=((s_jet hx h1).const_mul 2).mul_const (sin φ)
      apply D.congr_deriv
      ring
    · exact (hasDerivAt_sin φ).const_mul (2*rad x)
  · change HasDerivAt (fun u:ℝ=>1-2*u) (-2) x ∧ HasDerivAt (fun _ :ℝ=>1-2*x) 0 φ
    constructor
    · simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
    · exact hasDerivAt_const _ _
theorem true_metric {x:ℝ}(hx:0<x)(h1:x<1)(φ:ℝ):
    dot (tx x φ) (tx x φ)=1/(x*(1-x)) ∧
    dot (tx x φ) (ty x φ)=0 ∧
    dot (ty x φ) (ty x φ)=4*x*(1-x):=by
  have H:=sin_sq_add_cos_sq φ
  have S:=s_sq hx h1
  have P:=s_pos hx h1
  constructor
  · unfold dot tx
    norm_num [Fin.sum_univ_three]
    field_simp [P.ne',hx.ne',(sub_pos.mpr h1).ne']
    rw [S]
    ring_nf
    -- factor the trigonometric norm before eliminating it
    linear_combination (x*(1-x)*(1-2*x)^2)*H
  constructor
  · unfold dot tx ty
    norm_num [Fin.sum_univ_three]
    ring
  · unfold dot ty
    norm_num [Fin.sum_univ_three]
    calc
      _=4*rad x^2*(sin φ^2+cos φ^2):=by ring
      _=4*x*(1-x):=by rw [H,S,mul_one];ring
theorem actual_area_density {x:ℝ}(hx:0<x)(h1:x<1)(φ:ℝ):
    sqrt (dot (tx x φ) (tx x φ)*dot (ty x φ) (ty x φ)-
        dot (tx x φ) (ty x φ)^2)=2:=by
  obtain ⟨A,B,C⟩:=true_metric hx h1 φ
  rw [A,B,C]
  rw [show 1/(x*(1-x))*(4*x*(1-x))-(0:ℝ)^2=4 by field_simp [hx.ne',(sub_pos.mpr h1).ne'];ring]
  norm_num

def weightPoly:ℝ[X]:=X-X^2
theorem actual_zonal_eigen(ℓ:ℕ):
    derivative (weightPoly*derivative (realLeg ℓ))=C (-(ℓ:ℝ)*(ℓ+1))*realLeg ℓ:=by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  simp only [←Polynomial.derivative_map,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,realLeg_map,weightPoly]
  simpa [legOp] using leg_eigen ℓ
def scale(ℓ:ℕ):ℝ:=sqrt ((2*(ℓ:ℝ)+1)/(4*π))
def Y(ℓ:ℕ)(x:ℝ):ℝ:=scale ℓ*(realLeg ℓ).eval x
def grad(ℓ:ℕ)(x:ℝ):ℝ:=rad x*scale ℓ*(derivative (realLeg ℓ)).eval x
lemma scale_sq(ℓ:ℕ):scale ℓ^2=(2*(ℓ:ℝ)+1)/(4*π):=sq_sqrt (by positivity)
theorem actual_Y_jet(ℓ:ℕ)(x:ℝ):HasDerivAt (Y ℓ) (scale ℓ*(derivative (realLeg ℓ)).eval x) x:=
  ((realLeg ℓ).hasDerivAt x).const_mul _
theorem measured_grad_gram(ℓ:ℕ):
    AdS5CFT4.SUSY.RChannel.gram (derivative (realLeg ℓ)) (weightPoly*derivative (realLeg ℓ))=
      ((ℓ:ℝ)*(ℓ+1))*AdS5CFT4.SUSY.RChannel.gram (realLeg ℓ) (realLeg ℓ):=by
  have E:=parts (realLeg ℓ) (weightPoly*derivative (realLeg ℓ))
  rw [actual_zonal_eigen,gram_constR] at E
  simp [weightPoly] at E
  simpa [weightPoly] using E.symm
theorem actual_angular_norm(ℓ:ℕ):
    4*π*(∫x in (0:ℝ)..1,Y ℓ x^2)=1:=by
  have E:(fun x=>Y ℓ x^2)=fun x=>scale ℓ^2*((realLeg ℓ*realLeg ℓ).eval x):=by
    funext x;unfold Y;rw [eval_mul];ring
  rw [E,intervalIntegral.integral_const_mul]
  change 4*π*(scale ℓ^2*AdS5CFT4.SUSY.RChannel.gram (realLeg ℓ) (realLeg ℓ))=1
  rw [scale_sq,leg_norm]
  field_simp [pi_ne_zero,show 2*(ℓ:ℝ)+1≠0 by positivity]
theorem actual_angular_gradient_norm(ℓ:ℕ):
    4*π*(∫x in (0:ℝ)..1,grad ℓ x^2)=(ℓ:ℝ)*(ℓ+1):=by
  have E:(∫x in (0:ℝ)..1,grad ℓ x^2)=
      ∫x in (0:ℝ)..1,scale ℓ^2*((derivative (realLeg ℓ)*(weightPoly*derivative (realLeg ℓ))).eval x):=by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    unfold grad rad
    dsimp only
    rw [eval_mul,eval_mul,show weightPoly.eval x=x-x^2 by simp [weightPoly],mul_pow,mul_pow,
       sq_sqrt (by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])]
    ring
  rw [E,intervalIntegral.integral_const_mul]
  change 4*π*(scale ℓ^2*AdS5CFT4.SUSY.RChannel.gram (derivative (realLeg ℓ)) (weightPoly*derivative (realLeg ℓ)))=_
  rw [measured_grad_gram,scale_sq,leg_norm]
  field_simp [pi_ne_zero,show 2*(ℓ:ℝ)+1≠0 by positivity] <;>ring
#print axioms true_metric
#print axioms actual_angular_norm
#print axioms actual_angular_gradient_norm
end AdS5CFT4.Gauge.SphereShape.Angular
