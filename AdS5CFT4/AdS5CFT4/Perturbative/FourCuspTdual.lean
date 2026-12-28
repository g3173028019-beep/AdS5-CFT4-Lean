import AdS5CFT4.Perturbative.FourCuspEdges

/-! # Explicit inverse bosonic AdS T-dual of the boosted four-cusp sheet

Worldsheet orientation du∧dv; AdS radius is in target units. The original
complex spacetime coordinates are X=iχ, radial z=1/r. Derive χ from
actual elementary primitives and verify dχ=z² *dy (choice of orientation).
The reality contour for the original saddle and the classical disk
prescription are physical inputs; no quantum Buscher determinant is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Tdual
open Real Penrose AdS5CFT4.Moduli CircularString Set
set_option linter.unusedSimpArgs false

def hc (C S t : ℝ) :=C*cosh t+S*sinh t
def D (b u v : ℝ) :=cosh u*cosh v+b*sinh u*sinh v
def z (a b u v : ℝ) := D b u v/a
def Y (b u v : ℝ) : Four:=vec (sqrt (1+b^2)*sinh u*sinh v) (sinh u*cosh v) (cosh u*sinh v)
def y (a b u v : ℝ) (i : Fin 4) :=a*Y b u v i/D b u v
def WU (b v : ℝ) : Four:=vec (sqrt (1+b^2)*sinh v*cosh v) (cosh v^2) (-b*sinh v^2)
def WV (b u : ℝ) : Four:=vec (sqrt (1+b^2)*sinh u*cosh u) (-b*sinh u^2) (cosh u^2)
def minusI (u : ℝ) :=(sinh u*cosh u-u)/2
def plusI (u : ℝ) :=(sinh u*cosh u+u)/2
def chi (a b u v : ℝ) : Four:=vec (sqrt (1+b^2)*(sinh u^2-sinh v^2)/(2*a))
  (-(b*minusI u+plusI v)/a) ((plusI u+b*minusI v)/a)

theorem positive {b : ℝ} (B : |b|<1) (u v : ℝ) : 0<D b u v:=by
  have Q:=den_pos B (abs_tanh_lt_one u).le (abs_tanh_lt_one v).le
  have E : D b u v=cosh u*cosh v*den b (tanh u) (tanh v):=by
    unfold D den;rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh];field_simp <;>ring
  rw [E];positivity

theorem projection {a b : ℝ} (A : 0<a) (B : |b|<1) (u v : ℝ) :
    z a b u v=1/edgeZ a b (tanh u) (tanh v) ∧ y a b u v=edgeX a b (tanh u) (tanh v):=by
  have PD:=positive B u v
  have CD:=den_pos B (abs_tanh_lt_one u).le (abs_tanh_lt_one v).le
  have E : den b (tanh u) (tanh v)=D b u v/(cosh u*cosh v):=by
    simp only [den,D,tanh_eq_sinh_div_cosh];field_simp <;>ring
  constructor
  · rw [edgeZ,sqrt_tanh,sqrt_tanh,E,z];field_simp
  · funext i;unfold edgeX;rw [E];fin_cases i <;>simp [y,Y,vec,tanh_eq_sinh_div_cosh] <;>field_simp <;>ring

theorem hcjet (C S t : ℝ) : HasDerivAt (hc C S) (C*sinh t+S*cosh t) t:=
  ((hasDerivAt_cosh t).const_mul _).add ((hasDerivAt_sinh t).const_mul _)

theorem mobius {Nc Ns Dc Ds a t : ℝ} (P : hc Dc Ds t≠0) :
    HasDerivAt (fun x=>a*hc Nc Ns x/hc Dc Ds x)
      (a*(Ns*Dc-Nc*Ds)/hc Dc Ds t^2) t:=by
  have I:=((hcjet Nc Ns t).const_mul a).div (hcjet Dc Ds t) P
  apply I.congr_deriv;unfold hc;congr 1
  linear_combination a*(Ns*Dc-Nc*Ds)*(cosh_sq_sub_sinh_sq t)

def uc (v : ℝ) :=vec 0 0 (sinh v)
def us (b v : ℝ) :=vec (sqrt (1+b^2)*sinh v) (cosh v) 0
def vc (u : ℝ) :=vec 0 (sinh u) 0
def vs (b u : ℝ) :=vec (sqrt (1+b^2)*sinh u) 0 (cosh u)
theorem duform (b v x : ℝ) : hc (cosh v) (b*sinh v) x=D b x v:=by unfold D hc;ring
theorem dvform (b u x : ℝ) : hc (cosh u) (b*sinh u) x=D b u x:=by unfold D hc;ring
theorem nuform (b v x : ℝ) (i : Fin 4) : hc (uc v i) (us b v i) x=Y b x v i:=by
  fin_cases i <;>simp [uc,us,hc,Y,vec] <;>ring
theorem nvform (b u x : ℝ) (i : Fin 4) : hc (vc u i) (vs b u i) x=Y b u x i:=by
  fin_cases i <;>simp [vc,vs,hc,Y,vec] <;>ring
theorem yu {b : ℝ} (B : |b|<1) (a u v : ℝ) (i : Fin 4) :
    HasDerivAt (fun s=> y a b s v i) (a*WU b v i/D b u v^2) u:=by
  have P : hc (cosh v) (b*sinh v) u≠0:=by rw [duform];exact (positive B _ _).ne'
  have H:=mobius (a:=a) (Nc:=uc v i) (Ns:=us b v i) P
  have W : us b v i*cosh v-uc v i*(b*sinh v)=WU b v i:=by fin_cases i <;>simp [uc,us,WU,vec] <;>ring
  simpa only [W,duform,nuform,y] using H
theorem yv {b : ℝ} (B : |b|<1) (a u v : ℝ) (i : Fin 4) :
    HasDerivAt (fun s=> y a b u s i) (a*WV b u i/D b u v^2) v:=by
  have P : hc (cosh u) (b*sinh u) v≠0:=by rw [dvform];exact (positive B _ _).ne'
  have H:=mobius (a:=a) (Nc:=vc u i) (Ns:=vs b u i) P
  have W : vs b u i*cosh u-vc u i*(b*sinh u)=WV b u i:=by fin_cases i <;>simp [vc,vs,WV,vec] <;>ring
  simpa only [W,dvform,nvform,y] using H

theorem prim (t : ℝ) : HasDerivAt minusI (sinh t^2) t ∧ HasDerivAt plusI (cosh t^2) t:=by
  have H:=(hasDerivAt_sinh t).mul (hasDerivAt_cosh t)
  constructor
  · apply (((H.sub (hasDerivAt_id t)).div_const 2).congr_deriv);linear_combination (cosh_sq_sub_sinh_sq t)/2
  · apply (((H.add (hasDerivAt_id t)).div_const 2).congr_deriv);linear_combination -(cosh_sq_sub_sinh_sq t)/2

theorem chiu (a b u v : ℝ) (i : Fin 4) :
    HasDerivAt (fun s=>chi a b s v i) (WV b u i/a) u:=by
  fin_cases i
  · apply (((((hasDerivAt_sinh u).pow 2).sub_const _).const_mul _).div_const _).congr_deriv
    dsimp [WV,vec];ring
  · apply (((((prim u).1.const_mul b).add_const _).neg).div_const _).congr_deriv
    dsimp [WV,vec];ring
  · exact (((prim u).2.add_const _).div_const a)
  · simpa [chi,WV,vec] using hasDerivAt_const u (0:ℝ)
theorem chiv (a b u v : ℝ) (i : Fin 4) :
    HasDerivAt (fun s=>chi a b u s i) (-WU b v i/a) v:=by
  fin_cases i
  · apply (((((hasDerivAt_sinh v).pow 2).const_sub _).const_mul _).div_const _).congr_deriv
    dsimp [WU,vec];ring
  · exact ((((prim v).2.const_add _).neg).div_const a)
  · apply ((((prim v).1.const_mul b).const_add _).div_const _).congr_deriv;dsimp [WU,vec];ring
  · simpa [chi,WU,vec] using hasDerivAt_const v (0:ℝ)

theorem original_canonical_flux {a b : ℝ} (A : 0<a) (B : |b|<1) (u v : ℝ) (i : Fin 4) :
    deriv (fun s=>chi a b s v i) u / z a b u v^2=deriv (fun s=>y a b u s i) v ∧
    deriv (fun s=>chi a b u s i) v / z a b u v^2= -deriv (fun s=>y a b s v i) u :=by
  rw [(chiu _ _ _ _ _).deriv,(chiv _ _ _ _ _).deriv,(yv B _ _ _ _).deriv,(yu B _ _ _ _).deriv]
  unfold z;constructor <;>field_simp [A.ne',(positive B _ _).ne'] <;>ring

end AdS5CFT4.Perturbative.FourCusp.Tdual
#print axioms AdS5CFT4.Perturbative.FourCusp.Tdual.original_canonical_flux
