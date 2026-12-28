import AdS5CFT4.Perturbative.FourCuspBoundary
import AdS5CFT4.Perturbative.FourCuspWilsonKernel

/-! # Actual square contour and its opposite-edge gauge propagator

A boost turns the square into an arbitrary spacelike-diagonal ratio. The
transformed null edges remain straight, not just four null-separated points.
The quadratic separation and contracted tangent numerator are computed on
the actual affine line paths. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp
open Real Penrose AdS5CFT4.Moduli CircularString
set_option linter.unusedSimpArgs false

theorem second_edge_null {a b e p r : ℝ} (E : e^2=1) (N : den b p e≠0) (M : den b r e≠0) :
    dist (edgeX a b p e) (edgeX a b r e)=0:=by
  obtain ⟨T,U⟩:=line_y (a:=a) E N;obtain ⟨R,V⟩:=line_y (a:=a) E M
  rw [dist_eq,T,R,U,V];change _+(_ : ℝ)+(_ : ℝ)+(0-0)^2=0
  rw [←mul_sub,show a*e-b*(edgeX a b p e 1)-(a*e-b*(edgeX a b r e 1))= -b*(edgeX a b p e 1-edgeX a b r e 1) by ring]
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0≤1+b^2),E];ring

theorem dist_sym (x y : Four) : dist x y=dist y x:=by rw [dist_eq,dist_eq];ring
def chord (x : ℝ) (A B : Four) := mix (1-x) x A B
theorem four_dist (x y : ℝ) (A B C D : Four) :
    dist (chord x A B) (chord y C D)=
    (1-x)*(1-y)*dist A C+x*(1-y)*dist B C+(1-x)*y*dist A D+x*y*dist B D
      -x*(1-x)*dist A B-y*(1-y)*dist C D:=by
  simp only [dist_eq,chord,mix];ring
theorem tangent_dist (A B C D : Four) :
    2*minkowski4 (B-A) (D-C)=dist A D+dist B C-dist A C-dist B D:=by
  simp [dist_eq,minkowski4,Fin.sum_univ_four];ring
def S (a b : ℝ) :=8*a^2/(1+b)^2
def T (a b : ℝ) :=8*a^2/(1-b)^2

theorem corners {a b : ℝ} (L : |b|<1) :
    let A:=edgeX a b 1 1;let B:=edgeX a b (-1) 1;let C:=edgeX a b (-1) (-1);let D:=edgeX a b 1 (-1)
    dist A B=0 ∧ dist B C=0 ∧ dist C D=0 ∧ dist A D=0 ∧ dist A C=S a b ∧ dist B D=T a b:=by
  have N (p q : ℝ) (P : |p|≤1) (Q : |q|≤1) :=(den_pos L P Q).ne'
  have ⟨s,t⟩:=diagonals a L
  refine ⟨second_edge_null (by norm_num) (N _ _ (by norm_num) (by norm_num)) (N _ _ (by norm_num) (by norm_num)),
    first_edge_null (by norm_num) (N _ _ (by norm_num) (by norm_num)) (N _ _ (by norm_num) (by norm_num)),
    second_edge_null (by norm_num) (N _ _ (by norm_num) (by norm_num)) (N _ _ (by norm_num) (by norm_num)),
    first_edge_null (by norm_num) (N _ _ (by norm_num) (by norm_num)) (N _ _ (by norm_num) (by norm_num)),s,?_⟩
  exact (dist_sym _ _).trans t

theorem opposite_propagator {a b : ℝ} (L : |b|<1) (x y : ℝ) :
    let A:=edgeX a b 1 1;let B:=edgeX a b (-1) 1;let C:=edgeX a b (-1) (-1);let D:=edgeX a b 1 (-1)
    dist (chord x A B) (chord y C D)=(1-x)*(1-y)*S a b+x*y*T a b ∧
    2*minkowski4 (B-A) (D-C)= -(S a b+T a b) ∧
    dist (chord x B C) (chord y D A)=(1-x)*(1-y)*T a b+x*y*S a b ∧
    2*minkowski4 (C-B) (A-D)= -(S a b+T a b) :=by
  obtain ⟨ab,bc,cd,ad,ac,bd⟩:=corners (a:=a) L
  have da:=(dist_sym _ _).trans ad;have ca:=(dist_sym _ _).trans ac;have ba:=(dist_sym _ _).trans ab
  dsimp only;simp only [four_dist,tangent_dist,ab,bc,cd,ad,ac,bd,ca,ba,da]
  refine ⟨?_,?_,?_,?_⟩ <;>ring

end AdS5CFT4.Perturbative.FourCusp
#print axioms AdS5CFT4.Perturbative.FourCusp.opposite_propagator
