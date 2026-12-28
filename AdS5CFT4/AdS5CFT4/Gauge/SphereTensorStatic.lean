import AdS5CFT4.Gauge.GlobalGravitonTensorBinding
/-! Actual Schwarzschild-AdS5 round-frame tensor sector at arbitrary
mass, not an imported scalar perturbation. Lowest S³ tensor is a
constant symmetric traceless tensor in the left-invariant frame.
Local tensor equation uses previously verified general shifted
Einstein TT identity; here bind all curvature and angular jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor
open AdS5CFT4.Gauge.GlobalGraviton AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global Real Finset
open scoped BigOperators
def basisT:Tensor := fun i j=> if i=j then ![(1:ℝ),-1,0] i else 0
def pack(H Hr Hrr:ℝ):Jets:=⟨H,0,Hr,0,0,Hrr,basisT,0,0⟩
theorem basis_trace:∑i:Fin 3,basisT i i=0:=by norm_num [basisT,Fin.sum_univ_three]
theorem basis_symm(i j:Fin 3):basisT i j=basisT j i:=by fin_cases i <;>fin_cases j <;>norm_num [basisT]
theorem basis_div(j:Fin 3):∑a:Fin 3,intrinsicD basisT 0 a a j=0:=by
  fin_cases j <;>norm_num [intrinsicD,basisT,Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps]
theorem basis_rough(H Hr Hrr:ℝ)(i j:Fin 3):intrinsicRough (pack H Hr Hrr) i j= -6*basisT i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [intrinsicRough,intrinsicSecond,intrinsicPartial,intrinsicD,pack,basisT,Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps]
theorem basis_nonzero:basisT 0 0=1:=rfl
def residual(L m r:ℝ)(J:Jets)(i j:Fin 3):ℝ:=
    roughAngular r (F L m r) (FD L m r) J i j+
      2*angularTidal r (F L m r) (FD L m r) J.H J.T i j
theorem actual_black_connection{L m r:ℝ}(hr:0<r)(k a b:Ix):
    roundConnection (F L m) r k a b=C r (F L m r) (FD L m r) k a b:=
  round_components hr (dF L m hr) k a b
theorem actual_tensor_black {L m r:ℝ}(hr:0<r)(J:Jets)(l:ℕ)
    (tr:∑k:Fin 3,J.T k k=0)(symm:∀i j,J.T i j=J.T j i)
    (eig:∀i j,intrinsicRough J i j= -((l:ℝ)*(l+2)-2)*J.T i j)(i j:Fin 3):
    residual L m r J i j=
      (r^2*(2*J.Hvr+F L m r*J.Hrr+FD L m r*J.Hr)+3*r*(J.Hv+F L m r*J.Hr)-(l:ℝ)*(l+2)*J.H)*J.T i j:=by
  rw [residual,actual_rough_angular hr,actual_tidal hr _ _ _ _ _ _,tr,symm j i,eig]
  ring
theorem actual_lowest_static {L m r:ℝ}(hr:0<r)(H Hr Hrr:ℝ):
    (∀i j,residual L m r (pack H Hr Hrr) i j=0) ↔
      r^2*F L m r*Hrr+(r^2*FD L m r+3*r*F L m r)*Hr-8*H=0:=by
  have eig:∀i j,intrinsicRough (pack H Hr Hrr) i j= -(((2:ℕ):ℝ)*(2+2)-2)*(pack H Hr Hrr).T i j:=by
    intro i j
    rw [basis_rough]
    norm_num [pack]
  have O(i j:Fin 3):residual L m r (pack H Hr Hrr) i j=
    (r^2*F L m r*Hrr+(r^2*FD L m r+3*r*F L m r)*Hr-8*H)*basisT i j:=by
    rw [actual_tensor_black hr _ 2 basis_trace basis_symm eig]
    norm_num [pack]
    ring <;>simp
  constructor
  · intro H
    simpa [O,basis_nonzero] using H 0 0
  · intro h i j
    simp [O,h]
def radialP(L H r:ℝ):ℝ:=r^3*F L (mass L H) r
theorem radialP_jet {L H r:ℝ}(hr:0<r):
    HasDerivAt (radialP L H) (r^3*FD L (mass L H) r+3*r^2*F L (mass L H) r) r:=by
  convert (hasDerivAt_pow 3 r).mul (dF L (mass L H) hr) using 1
  · rfl
  · norm_num;ring
def radialFlux(L H:ℝ)(f:ℝ→ℝ)(r:ℝ):ℝ:=radialP L H r*deriv f r
theorem static_original_flux {L H r:ℝ}(hr:0<r)(f:ℝ→ℝ)(h₂:DifferentiableAt ℝ (deriv f) r):
    (∀i j,residual L (mass L H) r (pack (f r) (deriv f r) (deriv (deriv f) r)) i j=0)↔
      deriv (radialFlux L H f) r=8*r*f r:=by
  rw [actual_lowest_static hr]
  have D:HasDerivAt (radialFlux L H f)
      ((r^3*FD L (mass L H) r+3*r^2*F L (mass L H) r)*deriv f r+
        radialP L H r*deriv (deriv f) r) r:=(radialP_jet hr).mul h₂.hasDerivAt
  rw [D.deriv]
  unfold radialP
  constructor
  · intro h
    linear_combination r*h
  · intro h
    have E:r*(r^2*F L (mass L H) r*deriv (deriv f) r+
      (r^2*FD L (mass L H) r+3*r*F L (mass L H) r)*deriv f r-8*f r)=0:=by linear_combination h
    exact (mul_eq_zero.mp E).resolve_left hr.ne'
#print axioms basis_rough
#print axioms actual_black_connection
#print axioms actual_lowest_static
#print axioms static_original_flux
end AdS5CFT4.Gauge.SphereTensor
