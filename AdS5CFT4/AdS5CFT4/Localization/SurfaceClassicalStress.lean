import AdS5CFT4.Localization.SurfaceGauge
import Mathlib.Analysis.Complex.RealDeriv
/-! # Classical stress tensor of the actual Gukov–Witten singular scalar
The two Hermitian real fields are the real and imaginary parts of
f=(β+iγ)/(x+iy), so the existing complex scalar Φ=f/√2 has exactly
the literal residue of SurfaceGauge. The flat improved stress is
2/g² times [kinetic−½δ trace+⅙(δ□−∂∂)|f|²] in the stated trace
convention. Compute the real derivatives and the genuine local
second derivatives on the punctured plane. Eq.3 of 1812.08745 gives
the separate stress/anomaly normalization d₂/(36π²). This verifies
the continuous residue-dependent term, not the quantum b term. -/
open Real Complex Filter Finset MeasureTheory Set
open scoped Topology ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.SurfaceClassicalStress
def r2(x y:ℝ):ℝ:=x^2+y^2
def z(x y:ℝ):ℂ:=(x:ℂ)+(y:ℂ)*Complex.I
theorem z_norm(x y:ℝ):‖z x y‖^2=r2 x y:=by
  rw [←Complex.normSq_eq_norm_sq];simp [z,r2,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;>ring
theorem z_ne {x y:ℝ}(H:0< r2 x y):z x y≠0:=by intro E;have S:=z_norm x y;rw [E,norm_zero,zero_pow (by decide)] at S;linarith
def f(k w:ℂ):ℂ:=k/w
theorem actual_residue {m:ℕ}(n:Fin m→ℕ)(k:Fin m→ℂ)(x y:ℝ)(i:SurfaceGauge.Slot n):
    ((sqrt 2:ℝ):ℂ)*SurfaceGauge.phi n k (z x y) i i=f (k i.1) (z x y):=by
  simp only [SurfaceGauge.phi,Matrix.diagonal_apply_eq,f]
  have S:((sqrt 2:ℝ):ℂ)≠0:=by exact_mod_cast (show Real.sqrt 2≠0 by positivity)
  by_cases Z:z x y=0
  · simp [Z]
  · field_simp [S,Z] <;> ring
def d(k:ℂ)(x y:ℝ):ℂ:= -k/(z x y)^2
theorem holomorphic(k:ℂ){w:ℂ}(H:w≠0):HasDerivAt (f k) (-k/w^2) w:=by
  unfold f
  convert (hasDerivAt_const w k).fun_div (hasDerivAt_id w) H using 1 <;>simp
theorem dx(k:ℂ){x y:ℝ}(H:0< r2 x y):
    HasDerivAt (fun t:ℝ ↦f k (z t y)) (d k x y) x:=by
  have A:HasDerivAt (fun t:ℝ ↦z t y) (1:ℂ) x:=by
    unfold z;exact ((hasDerivAt_id' x).ofReal_comp).add_const _
  simpa [d,Function.comp_def,smul_eq_mul] using (holomorphic k (z_ne H)).scomp x A
theorem dy(k:ℂ){x y:ℝ}(H:0< r2 x y):
    HasDerivAt (fun t:ℝ ↦f k (z x t)) (Complex.I*d k x y) y:=by
  have A:HasDerivAt (fun t:ℝ ↦z x t) Complex.I y:=by
    unfold z;simpa using (((hasDerivAt_id' y).ofReal_comp).mul_const Complex.I).const_add (x:ℂ)
  simpa [d,Function.comp_def,smul_eq_mul] using (holomorphic k (z_ne H)).scomp y A
def q(k:ℂ):ℝ:=‖k‖^2
theorem grad_square(k:ℂ)(x y:ℝ):‖d k x y‖^2=q k/(r2 x y)^2:=by
  unfold d q
  rw [norm_div,norm_neg,norm_pow,div_pow,z_norm]
theorem grad_cross(k:ℂ)(x y:ℝ):(conj (d k x y)*(Complex.I*d k x y)).re=0:=by
  rw [show conj (d k x y)*(Complex.I*d k x y)=Complex.I*(d k x y*conj (d k x y)) by ring,
    Complex.mul_conj,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im]
  ring
def S(k:ℂ)(x y:ℝ):ℝ:=‖f k (z x y)‖^2
theorem S_formula(k:ℂ)(x y:ℝ):S k x y=q k/r2 x y:=by
  unfold S f q;rw [norm_div,div_pow,z_norm]
def sx(k:ℂ)(x y:ℝ):ℝ:= -2*q k*x/(r2 x y)^2
def sy(k:ℂ)(x y:ℝ):ℝ:= -2*q k*y/(r2 x y)^2
theorem rx(x y:ℝ):HasDerivAt (fun t ↦r2 t y) (2*x) x:=by
  unfold r2;convert ((hasDerivAt_id x).pow 2).add_const (y^2) using 1 <;>simp <;>ring
theorem ry(x y:ℝ):HasDerivAt (r2 x) (2*y) y:=by
  unfold r2;convert ((hasDerivAt_id y).pow 2).const_add (x^2) using 1 <;>simp <;>ring
theorem Sx(k:ℂ){x y:ℝ}(H:0< r2 x y):HasDerivAt (fun t ↦S k t y) (sx k x y) x:=by
  simp_rw [S_formula]
  convert (hasDerivAt_const x (q k)).fun_div (rx x y) H.ne' using 1 <;>unfold sx <;>ring
theorem Sy(k:ℂ){x y:ℝ}(H:0< r2 x y):HasDerivAt (S k x) (sy k x y) y:=by
  change HasDerivAt (fun t ↦ S k x t) (sy k x y) y
  simp_rw [S_formula]
  convert (hasDerivAt_const y (q k)).fun_div (ry x y) H.ne' using 1 <;>unfold sy <;>ring
def hxx(k:ℂ)(x y:ℝ):ℝ:= -2*q k/(r2 x y)^2+8*q k*x^2/(r2 x y)^3
def hyy(k:ℂ)(x y:ℝ):ℝ:= -2*q k/(r2 x y)^2+8*q k*y^2/(r2 x y)^3
def hxy(k:ℂ)(x y:ℝ):ℝ:=8*q k*x*y/(r2 x y)^3
theorem sx_dx(k:ℂ){x y:ℝ}(H:0< r2 x y):HasDerivAt (fun t ↦sx k t y) (hxx k x y) x:=by
  unfold sx hxx
  convert ((hasDerivAt_id x).const_mul (-2*q k)).fun_div ((rx x y).pow 2) (pow_ne_zero _ H.ne') using 1
  · funext t;simp only [Pi.pow_apply,id_eq]
  · simp only [Pi.pow_apply,id_eq,mul_one];field_simp [H.ne'] <;>ring
theorem sy_dy(k:ℂ){x y:ℝ}(H:0< r2 x y):HasDerivAt (sy k x) (hyy k x y) y:=by
  unfold sy hyy
  convert ((hasDerivAt_id y).const_mul (-2*q k)).fun_div ((ry x y).pow 2) (pow_ne_zero _ H.ne') using 1
  · funext t;simp only [Pi.pow_apply,id_eq]
  · simp only [Pi.pow_apply,id_eq,mul_one];field_simp [H.ne'] <;>ring
theorem sx_dy(k:ℂ){x y:ℝ}(H:0< r2 x y):HasDerivAt (sx k x) (hxy k x y) y:=by
  unfold sx hxy
  convert (hasDerivAt_const y (-2*q k*x)).fun_div ((ry x y).pow 2) (pow_ne_zero _ H.ne') using 1
  simp;field_simp [H.ne'] <;>ring
theorem punctured_x {x y:ℝ}(H:0< r2 x y):∀ᶠ t in 𝓝 x,0< r2 t y:=by
  exact (rx x y).continuousAt.eventually (Ioi_mem_nhds H)
theorem punctured_y {x y:ℝ}(H:0< r2 x y):∀ᶠ t in 𝓝 y,0< r2 x t:=by
  exact (ry x y).continuousAt.eventually (Ioi_mem_nhds H)
theorem actual_xx(k:ℂ){x y:ℝ}(H:0< r2 x y):
    HasDerivAt (fun t ↦deriv (fun u ↦S k u y) t) (hxx k x y) x:=by
  apply (sx_dx k H).congr_of_eventuallyEq
  exact (punctured_x H).mono fun t T ↦(Sx k T).deriv
theorem actual_yy(k:ℂ){x y:ℝ}(H:0< r2 x y):
    HasDerivAt (fun t ↦deriv (S k x) t) (hyy k x y) y:=by
  apply (sy_dy k H).congr_of_eventuallyEq
  exact (punctured_y H).mono fun t T ↦(Sy k T).deriv
theorem actual_xy(k:ℂ){x y:ℝ}(H:0< r2 x y):
    HasDerivAt (fun t ↦deriv (fun u ↦S k u t) x) (hxy k x y) y:=by
  apply (sx_dy k H).congr_of_eventuallyEq
  exact (punctured_y H).mono fun t T ↦(Sx k T).deriv
theorem laplacian(k:ℂ){x y:ℝ}(H:0< r2 x y):
    deriv (fun t ↦deriv (fun u ↦S k u y) t) x+deriv (fun t ↦deriv (S k x) t) y=4*q k/(r2 x y)^2:=by
  rw [(actual_xx k H).deriv,(actual_yy k H).deriv]
  unfold hxx hyy
  have R:r2 x y=x^2+y^2:=rfl
  calc _= -4*q k/(r2 x y)^2+8*q k*(x^2+y^2)/(r2 x y)^3:=by ring
       _=_:=by rw [←R];field_simp [H.ne'] <;> ring
def Tg(g:ℝ)(k:ℂ)(x y:ℝ)(i j:Fin 4):ℝ:=
  let G:Fin 4→ℂ:=![0,0,deriv (fun t ↦f k (z t y)) x,deriv (fun t ↦f k (z x t)) y]
  let h:Fin 4→Fin 4→ℝ:=fun i j ↦if i=2 ∧ j=2 then hxx k x y else if i=3 ∧ j=3 then hyy k x y else if (i=2 ∧ j=3)∨(i=3 ∧ j=2) then hxy k x y else 0
  let δ:ℝ:=if i=j then 1 else 0
  (2/g^2)*((conj (G i)*G j).re-δ*(‖G 2‖^2+‖G 3‖^2)/2+(δ*(h 2 2+h 3 3)-h i j)/6)
theorem parallel(g:ℝ)(k:ℂ){x y:ℝ}(H:0< r2 x y):
    Tg g k x y 0 0= -2*q k/(3*g^2*(r2 x y)^2):=by
  simp [Tg,Matrix.cons_val]
  rw [(dx k H).deriv,(dy k H).deriv,norm_mul,Complex.norm_I,one_mul,grad_square]
  have E:hxx k x y+hyy k x y=4*q k/(r2 x y)^2:=by
    rw [←(actual_xx k H).deriv,←(actual_yy k H).deriv,laplacian k H]
  rw [E]
  by_cases G:g=0
  · simp [G]
  · field_simp [G,H.ne'] <;> ring
def Q {m:ℕ}(n:Fin m→ℕ)(k:Fin m→ℂ):ℝ:=∑i:Fin m,(n i:ℝ)*q (k i)
def d2 {m:ℕ}(n:Fin m→ℕ)(k:Fin m→ℂ)(g:ℝ):ℝ:=24*π^2*Q n k/g^2
theorem parallel_Levi {m:ℕ}(n:Fin m→ℕ)(k:Fin m→ℂ)(g:ℝ){x y:ℝ}(H:0< r2 x y):
    (∑i:Fin m,(n i:ℝ)*Tg g (k i) x y 0 0)= -(d2 n k g)/(36*π^2*(r2 x y)^2):=by
  simp_rw [parallel g _ H]
  have E(i:Fin m):(n i:ℝ)*(-2*q (k i)/(3*g^2*(r2 x y)^2))=
      (-2/(3*g^2*(r2 x y)^2))*((n i:ℝ)*q (k i)):=by ring
  simp_rw [E]
  rw [←mul_sum];unfold d2 Q
  by_cases G:g=0
  · simp [G]
  · field_simp [G,H.ne',pi_ne_zero] <;>ring
#print axioms actual_residue
#print axioms actual_xy
#print axioms laplacian
#print axioms parallel_Levi
end AdS5CFT4.Localization.SurfaceClassicalStress
