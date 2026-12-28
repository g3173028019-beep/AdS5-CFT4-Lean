import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! # Actual PW mass truncation in canonical five-dimensional variables
The independent PW input is W(α,χ)=−exp(−2α)−(1/2)exp(4α)
cosh(2χ) in action R/4−3(∂α)²−(∂χ)²−P (arXiv:hep-th/0701142,
Eq.2.1–2.3; Pilch–Warner flow). Canonical variables are
x=2√6 α,y=2√2 χ and U=4W/L. This is not the FGPW
Leigh–Strassler potential. Differentiate the actual canonical
U to obtain its gradient, Hessian and the canonical V;
the UV masses and BF/standard weights are independently derived.
-/
open Real
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerPotential

def R(x:ℝ):ℝ:=exp (x/sqrt 6)
def U(L x y:ℝ):ℝ:=(-4/R x-2*R x^2*cosh (y/sqrt 2))/L
def Ux(L x y:ℝ):ℝ:=4/(L*sqrt 6)*(1/R x-R x^2*cosh (y/sqrt 2))
def Uy(L x y:ℝ):ℝ:= -2/(L*sqrt 2)*R x^2*sinh (y/sqrt 2)
def Uxx(L x y:ℝ):ℝ:= -4/(L*6)*(1/R x+2*R x^2*cosh (y/sqrt 2))
def Uxy(L x y:ℝ):ℝ:= -4/(L*sqrt 6*sqrt 2)*R x^2*sinh (y/sqrt 2)
def Uyy(L x y:ℝ):ℝ:= -1/L*R x^2*cosh (y/sqrt 2)
def V(L x y:ℝ):ℝ:=(Ux L x y^2+Uy L x y^2)/2-U L x y^2/3
def Vx(L x y:ℝ):ℝ:=Ux L x y*Uxx L x y+Uy L x y*Uxy L x y-2*(U L x y*Ux L x y)/3
def Vy(L x y:ℝ):ℝ:=Ux L x y*Uxy L x y+Uy L x y*Uyy L x y-2*(U L x y*Uy L x y)/3

theorem R_pos(x:ℝ):0<R x:=exp_pos _
theorem R_jet(x:ℝ):HasDerivAt R (R x/sqrt 6) x:=by
  unfold R
  simpa [div_eq_mul_inv] using (((hasDerivAt_id' x).div_const (sqrt 6)).exp)

theorem actual_Ux {L:ℝ}(L0:0<L)(x y:ℝ):HasDerivAt (fun t ↦U L t y) (Ux L x y) x:=by
  have H:=(((hasDerivAt_const x (-4:ℝ)).div (R_jet x) (R_pos x).ne').sub
    ((((R_jet x).pow 2).const_mul 2).mul_const (cosh (y/sqrt 2)))).div_const L
  apply H.congr_deriv
  unfold Ux
  try simp only [Pi.pow_apply]
  field_simp [L0.ne',(R_pos x).ne',show sqrt (6:ℝ)≠0 by positivity] <;>ring
theorem actual_Uy {L:ℝ}(L0:0<L)(x y:ℝ):HasDerivAt (U L x) (Uy L x y) y:=by
  have H:=((hasDerivAt_const y (-4/R x)).sub
    ((((hasDerivAt_id' y).div_const (sqrt 2)).cosh).const_mul (2*R x^2))).div_const L
  apply H.congr_deriv
  unfold Uy
  ring

theorem actual_Uxx {L:ℝ}(L0:0<L)(x y:ℝ):HasDerivAt (fun t ↦Ux L t y) (Uxx L x y) x:=by
  have H:=(((hasDerivAt_const x (1:ℝ)).div (R_jet x) (R_pos x).ne').sub
    (((R_jet x).pow 2).mul_const (cosh (y/sqrt 2)))).const_mul (4/(L*sqrt 6))
  apply H.congr_deriv
  unfold Uxx
  try simp only [Pi.pow_apply]
  have S:0<sqrt (6:ℝ):=by positivity
  field_simp [L0.ne',S.ne',(R_pos x).ne']
  norm_num <;>ring
theorem actual_Uxy {L:ℝ}(L0:0<L)(x y:ℝ):HasDerivAt (Ux L x) (Uxy L x y) y:=by
  have H:=((hasDerivAt_const y (1/R x)).sub
    ((((hasDerivAt_id' y).div_const (sqrt 2)).cosh).const_mul (R x^2))).const_mul (4/(L*sqrt 6))
  apply H.congr_deriv
  unfold Uxy
  ring
theorem actual_Uyx {L:ℝ}(L0:0<L)(x y:ℝ):HasDerivAt (fun t ↦Uy L t y) (Uxy L x y) x:=by
  have H:=((((R_jet x).pow 2).const_mul (-2/(L*sqrt 2))).mul_const (sinh (y/sqrt 2)))
  apply H.congr_deriv
  unfold Uxy
  try simp only [Pi.pow_apply]
  ring
theorem actual_Uyy {L:ℝ}(L0:0<L)(x y:ℝ):HasDerivAt (Uy L x) (Uyy L x y) y:=by
  have H:=(((hasDerivAt_id' y).div_const (sqrt 2)).sinh).const_mul (-2/(L*sqrt 2)*R x^2)
  apply H.congr_deriv
  unfold Uyy
  have S:0<sqrt (2:ℝ):=by positivity
  field_simp [L0.ne',S.ne']
  norm_num <;>ring

theorem actual_Vx {L:ℝ}(L0:0<L)(x y:ℝ):HasDerivAt (fun t ↦V L t y) (Vx L x y) x:=by
  have H:=((((actual_Uxx L0 x y).pow 2).add ((actual_Uyx L0 x y).pow 2)).div_const 2).sub
    (((actual_Ux L0 x y).pow 2).div_const 3)
  apply H.congr_deriv
  unfold Vx
  ring
theorem actual_Vy {L:ℝ}(L0:0<L)(x y:ℝ):HasDerivAt (V L x) (Vy L x y) y:=by
  have H:=((((actual_Uxy L0 x y).pow 2).add ((actual_Uyy L0 x y).pow 2)).div_const 2).sub
    (((actual_Uy L0 x y).pow 2).div_const 3)
  apply H.congr_deriv
  unfold Vy
  ring

theorem uv(L:ℝ):U L 0 0= -6/L ∧ Ux L 0 0=0 ∧ Uy L 0 0=0 ∧
    Uxx L 0 0= -2/L ∧Uxy L 0 0=0 ∧Uyy L 0 0= -1/L:=by
  simp [U,Ux,Uy,Uxx,Uxy,Uyy,R]
  constructor <;>ring

theorem uv_V(L:ℝ):V L 0 0= -12/L^2 ∧ Vx L 0 0=0 ∧Vy L 0 0=0:=by
  unfold V Vx Vy
  rw [(uv L).1,(uv L).2.1,(uv L).2.2.1]
  constructor
  · ring
  · constructor <;>ring

theorem massX {L:ℝ}(L0:0<L):HasDerivAt (fun x ↦Vx L x 0) (-4/L^2) 0:=by
  have A:DifferentiableAt ℝ (fun x ↦Uxx L x 0) 0:=by unfold Uxx R;fun_prop (disch:=positivity)
  have B:DifferentiableAt ℝ (fun x ↦Uxy L x 0) 0:=by unfold Uxy R;fun_prop
  have H:=(((actual_Uxx L0 0 0).mul A.hasDerivAt).add ((actual_Uyx L0 0 0).mul B.hasDerivAt)).sub
    ((((actual_Ux L0 0 0).mul (actual_Uxx L0 0 0)).const_mul 2).div_const 3)
  apply H.congr_deriv
  simp [U,Ux,Uy,Uxx,Uxy,R]
  ring

theorem massY {L:ℝ}(L0:0<L):HasDerivAt (Vy L 0) (-3/L^2) 0:=by
  have A:DifferentiableAt ℝ (Uxy L 0) 0:=by unfold Uxy;fun_prop
  have B:DifferentiableAt ℝ (Uyy L 0) 0:=by unfold Uyy;fun_prop
  have H:=(((actual_Uxy L0 0 0).mul A.hasDerivAt).add ((actual_Uyy L0 0 0).mul B.hasDerivAt)).sub
    ((((actual_Uy L0 0 0).mul (actual_Uyy L0 0 0)).const_mul 2).div_const 3)
  apply H.congr_deriv
  simp [U,Ux,Uy,Uyy,Uxy,R]
  ring

theorem BF_weight(Δ:ℝ):Δ*(Δ-4)= -4↔Δ=2:=by
  constructor
  · intro H
    nlinarith [sq_nonneg (Δ-2)]
  · rintro rfl;norm_num

theorem fermion_weight(Δ:ℝ):Δ*(Δ-4)= -3↔Δ=1 ∨ Δ=3:=by
  constructor
  · intro H
    have E:(Δ-1)*(Δ-3)=0:=by linear_combination H
    simpa [sub_eq_zero] using mul_eq_zero.mp E
  · rintro (rfl|rfl)<;>norm_num

#print axioms actual_Uxx
#print axioms actual_Vx
#print axioms massX
#print axioms massY
end AdS5CFT4.Localization.PilchWarnerPotential
