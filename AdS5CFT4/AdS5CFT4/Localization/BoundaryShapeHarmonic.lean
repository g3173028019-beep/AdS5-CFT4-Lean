import AdS5CFT4.Localization.BoundaryNeumannFree
/-! Waddell 2612.17536 (7.3),(7.39),(7.40): a genuine pair of
logarithmic IIB half-BPS harmonic functions on the positive quadrant.
Two real pole strengths A,B and slopes q1,q2 are positive (physical
relations to ℓ_s,g and stacks supplied separately). Actual real
log derivatives and harmonicity, and the selected globally positive
interior shape profile. No assertion of the full nonlinear IIB
Einstein and flux equations. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryShape

def logPole(x y:ℝ):ℝ:=log (x^2+y^2)
def poleDx(x y:ℝ):ℝ:=2*x/(x^2+y^2)
def poleDy(x y:ℝ):ℝ:=2*y/(x^2+y^2)
theorem pole_dx{x y:ℝ}(H:0<x^2+y^2):HasDerivAt (fun x↦logPole x y) (poleDx x y) x:=by
  unfold logPole poleDx
  convert ((hasDerivAt_pow 2 x).add_const (y^2)).log H.ne' using 1
  try simp
theorem pole_dy{x y:ℝ}(H:0<x^2+y^2):HasDerivAt (logPole x) (poleDy x y) y:=by
  unfold logPole poleDy
  convert ((hasDerivAt_pow 2 y).const_add (x^2)).log H.ne' using 1
  try simp
theorem pole_dxx{x y:ℝ}(H:0<x^2+y^2):HasDerivAt (fun x↦poleDx x y) (2/(x^2+y^2)-4*x^2/(x^2+y^2)^2) x:=by
  unfold poleDx
  apply (((hasDerivAt_id' x).const_mul 2).div ((hasDerivAt_pow 2 x).add_const (y^2)) H.ne').congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul]
  field_simp [H.ne'] <;> ring
theorem pole_dyy{x y:ℝ}(H:0<x^2+y^2):HasDerivAt (poleDy x) (2/(x^2+y^2)-4*y^2/(x^2+y^2)^2) y:=by
  unfold poleDy
  apply (((hasDerivAt_id' y).const_mul 2).div ((hasDerivAt_pow 2 y).const_add (x^2)) H.ne').congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul]
  field_simp [H.ne'] <;> ring
theorem pole_harmonic{x y:ℝ}(H:0<x^2+y^2):
    deriv (fun x↦poleDx x y) x+deriv (poleDy x) y=0:=by
  rw [(pole_dxx H).deriv,(pole_dyy H).deriv]
  field_simp [H.ne'] <;> ring

def h1(q A l x y:ℝ):ℝ:=q*x+A*(logPole (x+l) y-logPole (x-l) y)
def h2(q B k x y:ℝ):ℝ:=q*y+B*(logPole x (y+k)-logPole x (y-k))
def h1Dx(q A l x y:ℝ):ℝ:=q+A*(poleDx (x+l) y-poleDx (x-l) y)
def h1Dy(A l x y:ℝ):ℝ:=A*(poleDy (x+l) y-poleDy (x-l) y)
def h2Dx(B k x y:ℝ):ℝ:=B*(poleDx x (y+k)-poleDx x (y-k))
def h2Dy(q B k x y:ℝ):ℝ:=q+B*(poleDy x (y+k)-poleDy x (y-k))
theorem h1_dx{y:ℝ}(Y:0<y)(q A l x:ℝ):HasDerivAt (fun x↦h1 q A l x y) (h1Dx q A l x y) x:=by
  have P:=((pole_dx (x:=x+l) (y:=y) (by positivity)).comp x ((hasDerivAt_id' x).add_const l))
  have M:=((pole_dx (x:=x-l) (y:=y) (by positivity)).comp x ((hasDerivAt_id' x).sub_const l))
  convert ((hasDerivAt_id' x).const_mul q).add ((P.sub M).const_mul A) using 1
  · try rfl
  · unfold h1Dx
    try simp
theorem h1_dy{y:ℝ}(Y:0<y)(q A l x:ℝ):HasDerivAt (h1 q A l x) (h1Dy A l x y) y:=by
  exact (((pole_dy (x:=x+l) (y:=y) (by positivity)).sub (pole_dy (x:=x-l) (y:=y) (by positivity))).const_mul A).const_add (q*x)
theorem h2_dx{x:ℝ}(X:0<x)(q B k y:ℝ):HasDerivAt (fun x↦h2 q B k x y) (h2Dx B k x y) x:=by
  exact (((pole_dx (x:=x) (y:=y+k) (by positivity)).sub (pole_dx (x:=x) (y:=y-k) (by positivity))).const_mul B).const_add (q*y)
theorem h2_dy{x:ℝ}(X:0<x)(q B k y:ℝ):HasDerivAt (h2 q B k x) (h2Dy q B k x y) y:=by
  have P:=((pole_dy (x:=x) (y:=y+k) (by positivity)).comp y ((hasDerivAt_id' y).add_const k))
  have M:=((pole_dy (x:=x) (y:=y-k) (by positivity)).comp y ((hasDerivAt_id' y).sub_const k))
  convert ((hasDerivAt_id' y).const_mul q).add ((P.sub M).const_mul B) using 1
  · try rfl
  · unfold h2Dy
    try simp

def poleXX(x y:ℝ):ℝ:=2/(x^2+y^2)-4*x^2/(x^2+y^2)^2
def poleYY(x y:ℝ):ℝ:=2/(x^2+y^2)-4*y^2/(x^2+y^2)^2
theorem pole_sum{x y:ℝ}(H:0<x^2+y^2):poleXX x y+poleYY x y=0:=by
  unfold poleXX poleYY
  field_simp [H.ne'] <;> ring
theorem h1Dx_D{y:ℝ}(Y:0<y)(q A l x:ℝ):HasDerivAt (fun x↦h1Dx q A l x y)
    (A*(poleXX (x+l) y-poleXX (x-l) y)) x:=by
  have P:=((pole_dxx (x:=x+l) (y:=y) (by positivity)).comp x ((hasDerivAt_id' x).add_const l))
  have M:=((pole_dxx (x:=x-l) (y:=y) (by positivity)).comp x ((hasDerivAt_id' x).sub_const l))
  convert ((P.sub M).const_mul A).const_add q using 1
  · try rfl
  · unfold poleXX;simp
theorem h1Dy_D{y:ℝ}(Y:0<y)(A l x:ℝ):HasDerivAt (h1Dy A l x)
    (A*(poleYY (x+l) y-poleYY (x-l) y)) y:=
  ((pole_dyy (x:=x+l) (y:=y) (by positivity)).sub (pole_dyy (x:=x-l) (y:=y) (by positivity))).const_mul A
theorem h1_harmonic{y:ℝ}(Y:0<y)(q A l x:ℝ):
    deriv (fun x↦h1Dx q A l x y) x+deriv (h1Dy A l x) y=0:=by
  rw [(h1Dx_D Y q A l x).deriv,(h1Dy_D Y A l x).deriv]
  linear_combination A*(pole_sum (x:=x+l) (y:=y) (by positivity))-A*(pole_sum (x:=x-l) (y:=y) (by positivity))
theorem h2Dx_D{x:ℝ}(X:0<x)(B k y:ℝ):HasDerivAt (fun x↦h2Dx B k x y)
    (B*(poleXX x (y+k)-poleXX x (y-k))) x:=
  ((pole_dxx (x:=x) (y:=y+k) (by positivity)).sub (pole_dxx (x:=x) (y:=y-k) (by positivity))).const_mul B
theorem h2Dy_D{x:ℝ}(X:0<x)(q B k y:ℝ):HasDerivAt (h2Dy q B k x)
    (B*(poleYY x (y+k)-poleYY x (y-k))) y:=by
  have P:=((pole_dyy (x:=x) (y:=y+k) (by positivity)).comp y ((hasDerivAt_id' y).add_const k))
  have M:=((pole_dyy (x:=x) (y:=y-k) (by positivity)).comp y ((hasDerivAt_id' y).sub_const k))
  convert ((P.sub M).const_mul B).const_add q using 1
  · try rfl
  · unfold poleYY;simp
theorem h2_harmonic{x:ℝ}(X:0<x)(q B k y:ℝ):
    deriv (fun x↦h2Dx B k x y) x+deriv (h2Dy q B k x) y=0:=by
  rw [(h2Dx_D X B k y).deriv,(h2Dy_D X q B k y).deriv]
  linear_combination B*(pole_sum (x:=x) (y:=y+k) (by positivity))-B*(pole_sum (x:=x) (y:=y-k) (by positivity))

theorem logPole_gap{x y l:ℝ}(X:0<x)(Y:0<y)(L:0<l):
    logPole (x-l) y<logPole (x+l) y:=by
  unfold logPole
  apply Real.log_lt_log (by positivity)
  nlinarith [mul_pos X L]
theorem h1_bound{x y q A l:ℝ}(X:0<x)(Y:0<y)(L:0<l)(A0:0≤A):
    q*x≤h1 q A l x y:=by
  unfold h1
  exact le_add_of_nonneg_right (mul_nonneg A0 (sub_nonneg.mpr (logPole_gap X Y L).le))
theorem h2_swap(q B k x y:ℝ):h2 q B k x y=h1 q B k y x:=by
  unfold h2 h1 logPole
  rw [add_comm (x^2) ((y+k)^2),add_comm (x^2) ((y-k)^2)]
theorem h2_bound{x y q B k:ℝ}(X:0<x)(Y:0<y)(K:0<k)(B0:0≤B):
    q*y≤h2 q B k x y:=by rw [h2_swap];exact h1_bound Y X K B0

def shape(q1 q2 A B l k x y:ℝ):ℝ:=q1*q2*x*y/(h1 q1 A l x y*h2 q2 B k x y)
def numerator(q1 q2 x y:ℝ):ℝ:=q1*q2*x*y
theorem shape_pos_bound{x y q1 q2 A B l k:ℝ}(X:0<x)(Y:0<y)(Q:0<q1)(R:0<q2)
    (A0:0≤A)(B0:0≤B)(L:0<l)(K:0<k):0<shape q1 q2 A B l k x y ∧ shape q1 q2 A B l k x y≤1:=by
  have P:0<h1 q1 A l x y:=(mul_pos Q X).trans_le (h1_bound X Y L A0)
  have S:0<h2 q2 B k x y:=(mul_pos R Y).trans_le (h2_bound X Y K B0)
  constructor
  · unfold shape;positivity
  · unfold shape
    apply (div_le_one (mul_pos P S)).mpr
    have E:=mul_le_mul (h1_bound (q:=q1) X Y L A0) (h2_bound (q:=q2) X Y K B0) (by positivity) P.le
    nlinarith only [E]
theorem shape_equation{x y q1 q2 A B l k:ℝ}(X:0<x)(Y:0<y)(Q:0<q1)(R:0<q2)
    (A0:0≤A)(B0:0≤B)(L:0<l)(K:0<k):
    h1 q1 A l x y*h2 q2 B k x y*shape q1 q2 A B l k x y=numerator q1 q2 x y:=by
  have P:0<h1 q1 A l x y:=(mul_pos Q X).trans_le (h1_bound X Y L A0)
  have S:0<h2 q2 B k x y:=(mul_pos R Y).trans_le (h2_bound X Y K B0)
  unfold shape numerator;field_simp [P.ne',S.ne']
theorem numerator_harmonic(q1 q2 x y:ℝ):
    deriv (fun x↦deriv (fun z↦numerator q1 q2 z y) x) x+
    deriv (fun y↦deriv (numerator q1 q2 x) y) y=0:=by
  have A:∀z:ℝ,deriv (fun w↦numerator q1 q2 w y) z=q1*q2*y:=fun z↦by
    unfold numerator
    convert (((hasDerivAt_id' z).const_mul (q1*q2)).mul_const y).deriv using 1
    try simp
  have B:∀z:ℝ,deriv (numerator q1 q2 x) z=q1*q2*x:=fun z↦by
    unfold numerator
    convert ((hasDerivAt_id' z).const_mul (q1*q2*x)).deriv using 1
    try simp
  simp_rw [A,B,deriv_const]
  try ring
#print axioms pole_harmonic
#print axioms h1_harmonic
#print axioms h2_harmonic
#print axioms shape_equation
#print axioms numerator_harmonic
end AdS5CFT4.Localization.BoundaryShape
