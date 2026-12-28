import AdS5CFT4.Perturbative.FourCuspSaddle
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! # Actual Poincaré radial cutoff and four null edges

Compactify u,v by p=tanh u, q=tanh v. All four null edges live on z=0;
the two distinct spacelike diagonal Mandelstam moduli respond oppositely to
the boost. These are T-dual boundary variables; the scattering prescription
is a physical input, not a theorem about the full gauge/string path integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp
open Real Penrose NullCusp AdS5CFT4.Moduli CircularString Set
set_option linter.unusedSimpArgs false

def den (b p q : ℝ) := 1+b*p*q
def edgeX (a b p q : ℝ) : Four :=
  vec (a*sqrt (1+b^2)*p*q/den b p q) (a*p/den b p q) (a*q/den b p q)
def edgeZ (a b p q : ℝ) := a*sqrt (1-p^2)*sqrt (1-q^2)/den b p q
def dist (x y : Four) := minkowski4 (x-y) (x-y)
theorem den_pos {b p q : ℝ} (B : |b|<1) (P : |p|≤1) (Q : |q|≤1) : 0<den b p q :=by
  have K : |b*p*q|<1:=by
    rw [abs_mul,abs_mul];calc
      |b| * |p| * |q| ≤ |b| * 1 * 1:=mul_le_mul (mul_le_mul_of_nonneg_left P (abs_nonneg _)) Q (abs_nonneg _) (by positivity)
      _<1:=by simpa using B
  unfold den;linarith [(abs_lt.mp K).1]

theorem sqrt_tanh (u : ℝ) : sqrt (1-tanh u^2)=1/cosh u :=by
  apply (sqrt_eq_iff_eq_sq (by linarith [tanh_sq_lt_one u]) (by positivity)).2
  rw [tanh_eq_sinh_div_cosh];field_simp;linear_combination cosh_sq_sub_sinh_sq u

theorem cutoff {a b : ℝ} (A : 0<a) (B : |b|<1) (u v : ℝ) :
    0<(point a b u v).P ∧
    backZ (point a b u v)=edgeZ a b (tanh u) (tanh v) ∧
    backX (point a b u v)=edgeX a b (tanh u) (tanh v) :=by
  have P := den_pos B (abs_tanh_lt_one u).le (abs_tanh_lt_one v).le
  have E : cosh u*cosh v+b*(sinh u*sinh v)=cosh u*cosh v*den b (tanh u) (tanh v):=by
    simp [den,tanh_eq_sinh_div_cosh,div_eq_mul_inv];field_simp <;>ring
  have n : 0<cosh u*cosh v+b*(sinh u*sinh v):=by rw [E];positivity
  have x : (point a b u v).P=(cosh u*cosh v+b*(sinh u*sinh v))/a:=rfl
  refine ⟨x.symm ▸ div_pos n A,?_,?_⟩
  · rw [backZ,x,E,edgeZ,sqrt_tanh,sqrt_tanh];field_simp
  · have U : cosh u*tanh u=sinh u:=by rw [tanh_eq_sinh_div_cosh];field_simp
    have V : cosh v*tanh v=sinh v:=by rw [tanh_eq_sinh_div_cosh];field_simp
    funext i;simp only [backX,mix,backZ,x,E,zero_mul,add_zero];fin_cases i <;>
      dsimp [point,boost,continued,edgeX,vec] <;>field_simp [P.ne',A.ne',(cosh_pos u).ne',(cosh_pos v).ne'] <;>
      try (rw [←U,←V];ring)
    all_goals simp only [U,V,mul_zero]

theorem physical_patch {a b : ℝ} (A : 0<a) (B : |b|<1) (u v : ℝ) :
    poinc (edgeZ a b (tanh u) (tanh v)) (edgeX a b (tanh u) (tanh v))=point a b u v :=by
  obtain ⟨P,Z,X⟩:=cutoff A B u v
  rw [←Z,←X];exact point_back P (induced A.ne' b u v).1

theorem radial_zero {a b p q : ℝ} (A : 0<a) (B : |b|<1) (P : |p|≤1) (Q : |q|≤1) :
    edgeZ a b p q=0 ↔ |p|=1 ∨ |q|=1 :=by
  have S {x : ℝ} (X : |x|≤1) : sqrt (1-x^2)=0 ↔ |x|=1 :=by
    have h:=abs_nonneg x; have h2:=sq_abs x
    have n : 0≤1-x^2:=by nlinarith [sq_nonneg (1-|x|),mul_self_le_mul_self h X]
    rw [sqrt_eq_zero n];constructor <;> intro e <;> nlinarith
  unfold edgeZ;simp [A.ne',(den_pos B P Q).ne',S P,S Q]

def displacement (x y : Four) (i : Fin 4) := x i-y i
theorem line_x {e : ℝ} (E : e^2=1) {a b q : ℝ} (N : den b e q≠0) :
    edgeX a b e q 0=sqrt (1+b^2)*e*(edgeX a b e q 2) ∧ edgeX a b e q 1=a*e-b*(edgeX a b e q 2) :=by
  change a*sqrt (1+b^2)*e*q/den b e q=sqrt (1+b^2)*e*(a*q/den b e q) ∧ a*e/den b e q=a*e-b*(a*q/den b e q)
  constructor
  · ring
  · calc a*e/den b e q=(a*e*den b e q-b*(a*q))/den b e q:=by congr 1;unfold den;linear_combination -a*b*q*E
         _=a*e-b*(a*q/den b e q):=by rw [sub_div,mul_div_cancel_right₀ _ N];ring

theorem line_y {e : ℝ} (E : e^2=1) {a b p : ℝ} (N : den b p e≠0) :
    edgeX a b p e 0=sqrt (1+b^2)*e*(edgeX a b p e 1) ∧ edgeX a b p e 2=a*e-b*(edgeX a b p e 1) :=by
  change a*sqrt (1+b^2)*p*e/den b p e=sqrt (1+b^2)*e*(a*p/den b p e) ∧ a*e/den b p e=a*e-b*(a*p/den b p e)
  constructor
  · ring
  · calc a*e/den b p e=(a*e*den b p e-b*(a*p))/den b p e:=by congr 1;unfold den;linear_combination -a*b*p*E
         _=a*e-b*(a*p/den b p e):=by rw [sub_div,mul_div_cancel_right₀ _ N];ring

theorem dist_eq (x y : Four) : dist x y= -(x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2+(x 3-y 3)^2 :=by
  simp [dist,minkowski4,Fin.sum_univ_four];ring

theorem axis_null {b e : ℝ} (E : e^2=1) {x y : Four} (T : x 0-y 0=sqrt (1+b^2)*e*(x 2-y 2))
    (S : x 1-y 1= -b*(x 2-y 2)) (Z : x 3=y 3) : dist x y=0:=by
  rw [dist_eq,T,S,Z];simp only [sub_self,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,mul_pow,E,Real.sq_sqrt (by positivity : 0≤1+b^2)];ring

theorem first_edge_null {a b e q s : ℝ} (E : e^2=1) (N : den b e q≠0) (M : den b e s≠0) :
    dist (edgeX a b e q) (edgeX a b e s)=0:=by
  obtain ⟨T,U⟩:=line_x (a:=a) E N;obtain ⟨R,V⟩:=line_x (a:=a) E M
  exact axis_null E (by rw [T,R];ring) (by rw [U,V];ring) rfl

theorem diagonals (a : ℝ) {b : ℝ} (B : |b|<1) :
    dist (edgeX a b 1 1) (edgeX a b (-1) (-1))=8*a^2/(1+b)^2 ∧
    dist (edgeX a b 1 (-1)) (edgeX a b (-1) 1)=8*a^2/(1-b)^2:=by
  have A : 1+b≠0:=by linarith [(abs_lt.mp B).1]
  have C : 1-b≠0:=by linarith [(abs_lt.mp B).2]
  simp [dist_eq,edgeX,vec,den,sub_eq_add_neg] at *
  constructor <;>field_simp [A,C] <;>ring

end AdS5CFT4.Perturbative.FourCusp
#print axioms AdS5CFT4.Perturbative.FourCusp.physical_patch
#print axioms AdS5CFT4.Perturbative.FourCusp.diagonals
