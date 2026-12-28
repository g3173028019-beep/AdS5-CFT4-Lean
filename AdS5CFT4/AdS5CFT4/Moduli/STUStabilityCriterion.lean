import AdS5CFT4.Moduli.STUFullHessian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Strictly positive full thermodynamic Hessian criterion. Complete
the squares in the real symmetric three-charge Schur complement;
correct its three leading principal minors instead of retaining only
the determinant. This is the correct scope of the original STU
stability polynomial, not a dynamical stability claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Matrix
def Quad(A B C D E F u v w:ℝ):ℝ:=A*u^2+D*v^2+F*w^2+2*B*u*v+2*C*u*w+2*E*v*w
def minor(A B D:ℝ):ℝ:=A*D-B^2
def detQ(A B C D E F:ℝ):ℝ:=A*D*F+2*B*C*E-A*E^2-D*C^2-F*B^2
theorem Cholesky {A B C D E F:ℝ}(ap:A≠0)(mp:minor A B D≠0)(u v w:ℝ):
    Quad A B C D E F u v w=
    A*(u+B/A*v+C/A*w)^2+(minor A B D/A)*(v+(A*E-B*C)/minor A B D*w)^2+
      detQ A B C D E F/minor A B D*w^2:=by
  unfold Quad detQ
  field_simp [ap,mp]
  unfold minor
  ring
theorem actual_three_PD(A B C D E F:ℝ):
    (∀u v w:ℝ,0<u^2+v^2+w^2→0<Quad A B C D E F u v w) ↔
      0<A ∧ 0<minor A B D ∧ 0<detQ A B C D E F:=by
  constructor
  · intro H
    have ap:0<A:=by simpa [Quad] using H 1 0 0 (by norm_num)
    have h:=H (-B/A) 1 0 (by positivity)
    have q:Quad A B C D E F (-B/A) 1 0=minor A B D/A:=by unfold Quad minor;field_simp [ap.ne'];ring
    rw [q] at h
    have mp:0<minor A B D:=(div_pos_iff_of_pos_right ap).mp h
    let v:ℝ:= -(A*E-B*C)/minor A B D
    let u:ℝ:= -B/A*v-C/A
    have H3:=H u v 1 (by positivity)
    rw [Cholesky ap.ne' mp.ne'] at H3
    have u0:u+B/A*v+C/A*1=0:=by unfold u;ring
    have v0:v+(A*E-B*C)/minor A B D*1=0:=by unfold v;ring
    rw [u0,v0] at H3
    norm_num at H3
    exact ⟨ap,mp,(div_pos_iff_of_pos_right mp).mp H3⟩
  · rintro ⟨ap,mp,dp⟩ u v w h
    rw [Cholesky ap.ne' mp.ne']
    have k1:0≤A*(u+B/A*v+C/A*w)^2:=mul_nonneg ap.le (sq_nonneg _)
    have k2:0≤(minor A B D/A)*(v+(A*E-B*C)/minor A B D*w)^2:=
      mul_nonneg (div_nonneg mp.le ap.le) (sq_nonneg _)
    have k3:0≤detQ A B C D E F/minor A B D*w^2:=mul_nonneg (div_nonneg dp.le mp.le) (sq_nonneg _)
    by_cases w0:w=0
    · by_cases v0:v=0
      · subst w v
        have up:u≠0:=by intro e;subst u;norm_num at h
        simp
        exact mul_pos ap (sq_pos_of_ne_zero up)
      · subst w
        have k:0<minor A B D/A*v^2:=mul_pos (div_pos mp ap) (sq_pos_of_ne_zero v0)
        simp only [zero_mul,add_zero,pow_two,mul_zero] at *
        linarith
    · have k:0<detQ A B C D E F/minor A B D*w^2:=mul_pos (div_pos dp mp) (sq_pos_of_ne_zero w0)
      linarith
def va(x:Charge):ℝ:=2-x 0^2
def vb(x:Charge):ℝ:=x 0*x 1
def vc(x:Charge):ℝ:=x 0*x 2
def vd(x:Charge):ℝ:=2-x 1^2
def ve(x:Charge):ℝ:=x 1*x 2
def vf(x:Charge):ℝ:=2-x 2^2
def schurMat(x:Charge):Matrix (Fin 3) (Fin 3) ℝ:=
  !![va x,vb x,vc x;vb x,vd x,ve x;vc x,ve x,vf x]
theorem actual_schur_poly(x y:Charge):
    schur x y=Quad (va x) (vb x) (vc x) (vd x) (ve x) (vf x) (y 0) (y 1) (y 2):=by
  unfold schur zdiag zsum Quad va vb vc vd ve vf
  ring
theorem actual_minor(x:Charge):minor (va x) (vb x) (vd x)=4-2*(x 0^2+x 1^2):=by
  unfold minor va vb vd;ring
theorem actual_det_poly(x:Charge):
    detQ (va x) (vb x) (vc x) (vd x) (ve x) (vf x)=4*detPolynomial (fun i=>x i^2):=by
  unfold detQ va vb vc vd ve vf detPolynomial;ring
theorem actual_matrix_det(x:Charge):
    (schurMat x).det=4*detPolynomial (fun i=>x i^2):=by
  rw [←actual_det_poly]
  rw [Matrix.det_fin_three]
  simp [schurMat,detQ]
  ring
def posY(y:Charge):ℝ:=y 0^2+y 1^2+y 2^2
def fullForm(α:ℝ)(x y:Charge):ℝ:=(2*α/3+zsum x y/3)^2+schur x y/3
theorem full_PD_iff(x:Charge):
    (∀α:ℝ,∀y:Charge,0<α^2+posY y→0<fullForm α x y) ↔
      (∀y:Charge,0<posY y→0<schur x y):=by
  constructor
  · intro H y p
    have h:=H (-zsum x y/2) y (by positivity)
    unfold fullForm at h
    have e:2*(-zsum x y/2)/3+zsum x y/3=0:=by ring
    rw [e,zero_pow (by decide),zero_add] at h
    linarith
  · intro H α y p
    by_cases yp:0<posY y
    · have h:=H y yp
      unfold fullForm
      linarith [sq_nonneg (2*α/3+zsum x y/3)]
    · have e:posY y=0:=le_antisymm (le_of_not_gt yp) (by unfold posY;positivity)
      unfold posY at e p
      have y0:y 0=0:=by nlinarith [sq_nonneg (y 1),sq_nonneg (y 2)]
      have y1:y 1=0:=by nlinarith [sq_nonneg (y 0),sq_nonneg (y 2)]
      have y2:y 2=0:=by nlinarith [sq_nonneg (y 0),sq_nonneg (y 1)]
      have a:α≠0:=by intro h;rw [h,y0,y1,y2] at p;norm_num at p
      unfold fullForm zsum schur zdiag
      rw [y0,y1,y2]
      norm_num
      have hn:2*α/3≠0:=by intro h;apply a;linarith
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (by positivity)
theorem schur_PD_criterion (x:Charge):
    (∀y:Charge,0<posY y→0<schur x y) ↔
      x 0^2<2 ∧ x 0^2+x 1^2<2 ∧ 0<detPolynomial (fun i=>x i^2):=by
  have h: (∀y:Charge,0<posY y→0<schur x y) ↔
      (∀u v w:ℝ,0<u^2+v^2+w^2→0<Quad (va x) (vb x) (vc x) (vd x) (ve x) (vf x) u v w):=by
    constructor
    · intro h u v w hp
      let y:Charge:=![u,v,w]
      have p:0<posY y:=by simpa [posY,y] using hp
      have e:=h y p
      rw [actual_schur_poly] at e
      simpa [y] using e
    · intro h y p
      rw [actual_schur_poly]
      exact h (y 0) (y 1) (y 2) p
  rw [h,actual_three_PD,actual_minor,actual_det_poly]
  unfold va
  constructor
  · rintro ⟨a,b,c⟩;exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩;exact ⟨by linarith,by linarith,by linarith⟩
theorem true_Hessian_criterion (x:Charge):
    (∀α:ℝ,∀y:Charge,0<α^2+posY y→0<fullForm α x y) ↔
      x 0^2<2 ∧ x 0^2+x 1^2<2 ∧ 0<detPolynomial (fun i=>x i^2):=by
  rw [full_PD_iff,schur_PD_criterion]
theorem actual_energy_PD_criterion {s:ℝ}(sp:0<s)(x:Charge):
    (∀α:ℝ,∀y:Charge,0<α^2+posY y→
      0<deriv (deriv (fun t=>energy0 (s*sf α t) (fun i=>s*cf (x i) (drift α x y i) t))) 0) ↔
      x 0^2<2 ∧ x 0^2+x 1^2<2 ∧ 0<detPolynomial (fun i=>x i^2):=by
  rw [←true_Hessian_criterion]
  constructor
  · intro h α y p
    have e:=h α y p
    rw [true_full_hessian sp] at e
    exact (mul_pos_iff_of_pos_left (exp_pos _)).mp e
  · intro h α y p
    rw [true_full_hessian sp]
    exact mul_pos (exp_pos _) (h α y p)
#print axioms actual_three_PD
#print axioms actual_matrix_det
#print axioms actual_energy_PD_criterion
end AdS5CFT4.Moduli.STU
