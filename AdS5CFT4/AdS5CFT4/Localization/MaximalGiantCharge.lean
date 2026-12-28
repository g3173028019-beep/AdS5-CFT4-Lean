import AdS5CFT4.Localization.MaximalGiantLimit
/-! # Regular maximal giant homogeneous modes and the negative charge
The actual quadratic action from the regular DBI+WZ expansion has
the azimuthal WZ symplectic term. The two circular oscillator
branches have frequencies 1 and 3 in units of global AdS time;
only the first saturates the E=J comparison, and its *relative*
angular charge is negative. This is not the interior fixed-charge
breathing oscillator. No all-mode/worldvolume quantum extension is
asserted.
-/
noncomputable section
open Real Matrix
namespace AdS5CFT4.Localization.MaximalGiantCharge
open MaximalGiantCartesian MaximalGiantLimit

def px(x y vx vy:ℝ):ℝ:=vx+2*y
def py(x y vx vy:ℝ):ℝ:=vy-2*x
def forceX(x y vx vy:ℝ):ℝ:=3*x-2*vy
def forceY(x y vx vy:ℝ):ℝ:=3*y+2*vx

theorem px_true(x y vx vy:ℝ):HasDerivAt (fun w↦quadratic x y w vy) (px x y vx vy) vx:=by
  unfold quadratic square angular px
  have D:=(((hasDerivAt_pow 2 vx).add_const (vy^2)).div_const 2).add_const (3*(x^2+y^2)/2)
  have E:=(((hasDerivAt_id' vx).const_mul y).const_sub (x*vy)).const_mul 2
  convert D.sub E using 1 <;>simp <;>ring
theorem py_true(x y vx vy:ℝ):HasDerivAt (fun w↦quadratic x y vx w) (py x y vx vy) vy:=by
  unfold quadratic square angular py
  have D:=(((hasDerivAt_pow 2 vy).const_add (vx^2)).div_const 2).add_const (3*(x^2+y^2)/2)
  have E:=(((hasDerivAt_id' vy).const_mul x).sub_const (y*vx)).const_mul 2
  convert D.sub E using 1 <;>simp <;>ring
theorem forceX_true(x y vx vy:ℝ):HasDerivAt (fun z↦quadratic z y vx vy) (forceX x y vx vy) x:=by
  unfold quadratic square angular forceX
  have D:=((((hasDerivAt_pow 2 x).add_const (y^2)).const_mul 3).div_const 2).const_add ((vx^2+vy^2)/2)
  have E:=(((hasDerivAt_id' x).mul_const vy).sub_const (y*vx)).const_mul 2
  convert D.sub E using 1 <;>simp <;>ring
theorem forceY_true(x y vx vy:ℝ):HasDerivAt (fun z↦quadratic x z vx vy) (forceY x y vx vy) y:=by
  unfold quadratic square angular forceY
  have D:=((((hasDerivAt_pow 2 y).const_add (x^2)).const_mul 3).div_const 2).const_add ((vx^2+vy^2)/2)
  have E:=(((hasDerivAt_id' y).mul_const vx).const_sub (x*vy)).const_mul 2
  convert D.sub E using 1 <;>simp <;>ring

def charge(x y vx vy:ℝ):ℝ:=x*py x y vx vy-y*px x y vx vy
def deltaEnergy(x y vx vy:ℝ):ℝ:=vx*px x y vx vy+vy*py x y vx vy-quadratic x y vx vy
theorem charge_eq(x y vx vy:ℝ):charge x y vx vy=angular x y vx vy-2*square x y:=by
  unfold charge px py angular square
  ring
theorem energy_eq(x y vx vy:ℝ):deltaEnergy x y vx vy=square vx vy/2-3*square x y/2:=by
  unfold deltaEnergy quadratic px py square angular
  ring

/-- Actual time-evolution Euler–Lagrange equation in a regular chart,
not a singular coordinate limit at the collapsed azimuth. -/
theorem equations(x y:ℝ→ℝ)(t:ℝ)
    (X:DifferentiableAt ℝ x t)(Y:DifferentiableAt ℝ y t)
    (V:DifferentiableAt ℝ (deriv x) t)(W:DifferentiableAt ℝ (deriv y) t):
    (deriv (fun s↦deriv (fun v↦quadratic (x s) (y s) v (deriv y s)) (deriv x s)) t=
        deriv (fun z↦quadratic z (y t) (deriv x t) (deriv y t)) (x t) ∧
     deriv (fun s↦deriv (fun v↦quadratic (x s) (y s) (deriv x s) v) (deriv y s)) t=
        deriv (fun z↦quadratic (x t) z (deriv x t) (deriv y t)) (y t)) ↔
    (deriv (deriv x) t+4*deriv y t-3*x t=0 ∧ deriv (deriv y) t-4*deriv x t-3*y t=0) :=by
  simp_rw [(px_true ..).deriv,(py_true ..).deriv,(forceX_true ..).deriv,(forceY_true ..).deriv]
  unfold px py forceX forceY
  rw [((V.hasDerivAt.fun_add (Y.hasDerivAt.const_mul 2))).deriv,
    ((W.hasDerivAt.fun_sub (X.hasDerivAt.const_mul 2))).deriv]
  constructor <;> rintro ⟨A,B⟩ <;> constructor <;>linarith

def circX(a ω t:ℝ):ℝ:=a*cos (ω*t)
def circY(a ω t:ℝ):ℝ:=a*sin (ω*t)
theorem circX_D(a ω t:ℝ):HasDerivAt (circX a ω) (-ω*circY a ω t) t:=by
  unfold circX circY
  convert (((hasDerivAt_id' t).const_mul ω).cos.const_mul a) using 1
  simp <;>ring
theorem circY_D(a ω t:ℝ):HasDerivAt (circY a ω) (ω*circX a ω t) t:=by
  unfold circX circY
  convert (((hasDerivAt_id' t).const_mul ω).sin.const_mul a) using 1
  simp <;>ring
theorem circX_DD(a ω t:ℝ):HasDerivAt (deriv (circX a ω)) (-ω^2*circX a ω t) t:=by
  have F:deriv (circX a ω)=fun s↦ -ω*circY a ω s:=funext (fun s↦(circX_D a ω s).deriv)
  rw [F]
  convert (circY_D a ω t).const_mul (-ω) using 1 <;>ring
theorem circY_DD(a ω t:ℝ):HasDerivAt (deriv (circY a ω)) (-ω^2*circY a ω t) t:=by
  have F:deriv (circY a ω)=fun s↦ω*circX a ω s:=funext (fun s↦(circY_D a ω s).deriv)
  rw [F]
  convert (circX_D a ω t).const_mul ω using 1 <;>ring
theorem circular_branches{a:ℝ}(A:a≠0)(ω:ℝ):
    (∀ t:ℝ,deriv (deriv (circX a ω)) t+4*deriv (circY a ω) t-3*circX a ω t=0 ∧
      deriv (deriv (circY a ω)) t-4*deriv (circX a ω) t-3*circY a ω t=0) ↔ ω=1∨ω=3:=by
  simp_rw [(circX_DD ..).deriv,(circY_DD ..).deriv,(circX_D ..).deriv,(circY_D ..).deriv]
  constructor
  · intro H
    have E: -ω^2*a+4*(ω*a)-3*a=0:=by simpa [circX] using (H 0).1
    have K:(ω-1)*(ω-3)=0:=by
      have F:(ω-1)*(ω-3)*a=0:=by linear_combination -E
      exact (mul_eq_zero.mp F).resolve_right A
    exact (mul_eq_zero.mp K).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl|rfl) t <;>constructor<;>ring
theorem circular_radius(a ω t:ℝ):
    square (circX a ω t) (circY a ω t)=a^2:=by
  unfold square circX circY
  calc _ = a^2*(sin (ω*t)^2+cos (ω*t)^2) := by ring
       _ = _ := by rw [sin_sq_add_cos_sq,mul_one]
theorem circular_charge_energy(a ω t:ℝ):
    charge (circX a ω t) (circY a ω t) (deriv (circX a ω) t) (deriv (circY a ω) t)=(ω-2)*a^2∧
    deltaEnergy (circX a ω t) (circY a ω t) (deriv (circX a ω) t) (deriv (circY a ω) t)=
      (ω^2-3)/2*a^2:=by
  rw [charge_eq,energy_eq,(circX_D a ω t).deriv,(circY_D a ω t).deriv,circular_radius]
  have Q: (circX a ω t)^2+(circY a ω t)^2=a^2:=circular_radius a ω t
  unfold angular square
  constructor
  · calc _ = (ω-2)*((circX a ω t)^2+(circY a ω t)^2) := by rw [←Q];ring
         _ = _ := by rw [Q]
  · calc _ = (ω^2-3)/2*((circX a ω t)^2+(circY a ω t)^2) := by rw [←Q];ring
         _ = _ := by rw [Q]
theorem negative_BPS(a t N:ℝ):
    N*charge (circX a 1 t) (circY a 1 t) (deriv (circX a 1) t) (deriv (circY a 1) t)= -N*a^2∧
    N*deltaEnergy (circX a 1 t) (circY a 1 t) (deriv (circX a 1) t) (deriv (circY a 1) t)= -N*a^2:=by
  rw [(circular_charge_energy a 1 t).1,(circular_charge_energy a 1 t).2]
  constructor <;>ring

/-- Canonical dp∧dq in the BPS phase plane and its inverse bracket.
Along the BPS solutions at t=0, v_x=−y,v_y=x and p_x=y,p_y=−x. -/
theorem bps_momentum(x y:ℝ):px x y (-y) x=y∧py x y (-y) x= -x:=by
  unfold px py
  constructor <;>ring
theorem bps_dx(x y u v:ℝ):
    HasDerivAt (fun t:ℝ↦px (x+t*u) (y+t*v) (-(y+t*v)) (x+t*u)) v 0:=by
  simp_rw [(bps_momentum ..).1]
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add y
theorem bps_dy(x y u v:ℝ):
    HasDerivAt (fun t:ℝ↦py (x+t*u) (y+t*v) (-(y+t*v)) (x+t*u)) (-u) 0:=by
  simp_rw [(bps_momentum ..).2]
  simpa only [one_mul,Pi.neg_apply] using (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add x).fun_neg
/-- Derivatives of momenta along the BPS plane, not momenta
evaluated at zero coordinate with arbitrary velocity. -/
def bpsOmega(N u v U V:ℝ):ℝ:=
  N*(px u v (-v) u*U-px U V (-V) U*u+py u v (-v) u*V-py U V (-V) U*v)
theorem bps_symplectic(N u v U V:ℝ):bpsOmega N u v U V= -2*N*(u*V-v*U):=by
  unfold bpsOmega px py
  ring
theorem actual_pullback(N x y u v U V:ℝ):
    N*(deriv (fun t:ℝ↦px (x+t*u) (y+t*v) (-(y+t*v)) (x+t*u)) 0*U-
      deriv (fun t:ℝ↦px (x+t*U) (y+t*V) (-(y+t*V)) (x+t*U)) 0*u+
      deriv (fun t:ℝ↦py (x+t*u) (y+t*v) (-(y+t*v)) (x+t*u)) 0*V-
      deriv (fun t:ℝ↦py (x+t*U) (y+t*V) (-(y+t*V)) (x+t*U)) 0*v)=
      bpsOmega N u v U V:=by
  rw [(bps_dx x y u v).deriv,(bps_dx x y U V).deriv,(bps_dy x y u v).deriv,(bps_dy x y U V).deriv]
  unfold bpsOmega px py
  ring

def symplecticMatrix(N:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![0,-2*N;2*N,0]
def poissonMatrix(N:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![0,1/(2*N);-1/(2*N),0]
theorem actual_form(N u v U V:ℝ):
    (∑i:Fin 2,∑j:Fin 2,(![u,v] : Fin 2→ℝ) i*symplecticMatrix N i j*(![U,V] : Fin 2→ℝ) j)=
       bpsOmega N u v U V:=by
  rw [bps_symplectic]
  simp [symplecticMatrix,Fin.sum_univ_two]
  ring
theorem actual_inverse{N:ℝ}(N0:0<N):
    symplecticMatrix N*poissonMatrix N=1∧poissonMatrix N*symplecticMatrix N=1:=by
  constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    simp [symplecticMatrix,poissonMatrix,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [N0.ne'] <;>ring
def complexBracket(N:ℝ):ℂ:=
  ∑i:Fin 2,∑j:Fin 2,(![1,Complex.I]:Fin 2→ℂ) i*(poissonMatrix N i j:ℂ)*(![1,-Complex.I]:Fin 2→ℂ) j
theorem actual_complex_bracket{N:ℝ}(N0:0<N):complexBracket N= -Complex.I/(N:ℂ):=by
  unfold complexBracket
  simp [poissonMatrix,Fin.sum_univ_two]
  push_cast
  have E:(N:ℂ)≠0:=by exact_mod_cast N0.ne'
  field_simp [E]
  <;>ring
#print axioms actual_inverse
#print axioms actual_complex_bracket
#print axioms equations
#print axioms circular_branches
#print axioms negative_BPS
#print axioms bps_symplectic
end AdS5CFT4.Localization.MaximalGiantCharge
