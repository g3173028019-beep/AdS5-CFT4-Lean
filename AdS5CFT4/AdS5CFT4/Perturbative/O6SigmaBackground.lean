import Mathlib

/-! Actual bosonic S⁵ sigma-model background inherited by the
low-energy long GKP string. In a parallel frame along a unit
great circle, one tangent component follows the circle and
four are orthogonal to its plane. The sphere-normal component
is sqrt(1−e²|y|²), so no unphysical sixth tangent is counted.
Derive actual coordinate derivative Gram before any quadratic
approximation. Physical low-energy decoupling from heavy GS
modes is a separate input of Alday–Maldacena 0708.0672 §3.2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Sigma
open Real Finset
abbrev V5:=Fin 5→ℝ
abbrev V6:=(Fin 2⊕Fin 4)→ℝ

def dot5(y v:V5):ℝ:=∑i,y i*v i
def norm5(y:V5):ℝ:=∑i,(y i)^2
def transverse4(y:V5):ℝ:=∑i:Fin 4,(y i.succ)^2
def radius(e:ℝ)(y:V5):ℝ:=sqrt (1-e^2*norm5 y)
def radialJet(e:ℝ)(y v:V5):ℝ:=-e^2*dot5 y v/radius e y
def gram(X Y:V6):ℝ:=∑i,X i*Y i

def rotate(t a b:ℝ)(c:Fin 4→ℝ):V6
  | Sum.inl i=>if i=0 then cos t*a-sin t*b else sin t*a+cos t*b
  | Sum.inr i=>c i

def sphere(e:ℝ)(θ:ℝ→ℝ)(y:ℝ→V5)(x:ℝ):V6:=
  rotate (θ x) (radius e (y x)) (e*y x 0) (fun i=>e*y x i.succ)

theorem frame_gram(t a b A B:ℝ)(c C:Fin 4→ℝ):
    gram (rotate t a b c) (rotate t A B C)=a*A+b*B+∑i,c i*C i:=by
  simp [gram,rotate,Fintype.sum_sum_type,Fin.sum_univ_two]
  linear_combination (a*A+b*B)*Real.sin_sq_add_cos_sq t

theorem norm_split(y:V5):norm5 y=(y 0)^2+transverse4 y:=by
  simp [norm5,transverse4,Fin.sum_univ_succ]

theorem sphere_unit(e:ℝ)(θ:ℝ→ℝ)(y:ℝ→V5)(x:ℝ)
    (A:0≤1-e^2*norm5 (y x)):
    gram (sphere e θ y x) (sphere e θ y x)=1:=by
  rw [sphere,frame_gram]
  have H: (radius e (y x))^2=1-e^2*norm5 (y x):=Real.sq_sqrt A
  have E:(∑i:Fin 4,e*y x i.succ*(e*y x i.succ))=e^2*transverse4 (y x):=by
    unfold transverse4
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  rw [←pow_two,H,E]
  rw [norm_split]
  ring

theorem radius_jet(e:ℝ){y:ℝ→V5}{x:ℝ}{v:V5}
    (D:∀i,HasDerivAt (fun z=>y z i) (v i) x)
    (A:0<1-e^2*norm5 (y x)):
    HasDerivAt (fun z=>radius e (y z)) (radialJet e (y x) v) x:=by
  have S:HasDerivAt (fun z=>norm5 (y z)) (2*dot5 (y x) v) x:=by
    have G:=HasDerivAt.fun_sum (u:=univ) (fun i _=>(D i).pow 2)
    unfold norm5 dot5
    convert G using 1
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;simp;ring
  have H:HasDerivAt (fun z=>1-e^2*norm5 (y z)) (-2*e^2*dot5 (y x) v) x:=by
    convert ((hasDerivAt_const x (1:ℝ)).sub (S.const_mul (e^2))) using 1
    ring
  unfold radialJet radius
  convert H.sqrt A.ne' using 1
  field_simp [(sqrt_pos.2 A).ne'] <;>ring

def tangent(e k:ℝ)(θ:ℝ)(y v:V5):V6:=
  rotate θ (radialJet e y v-k*e*y 0) (e*v 0+k*radius e y) (fun i=>e*v i.succ)

theorem true_tangent(e:ℝ){θ:ℝ→ℝ}{y:ℝ→V5}{x k:ℝ}{v:V5}
    (C:HasDerivAt θ k x)(D:∀i,HasDerivAt (fun z=>y z i) (v i) x)
    (A:0<1-e^2*norm5 (y x))(i:Fin 2⊕Fin 4):
    HasDerivAt (fun z=>sphere e θ y z i) (tangent e k (θ x) (y x) v i) x:=by
  have R:=radius_jet e D A
  have Y:HasDerivAt (fun z=>e*y z 0) (e*v 0) x:=(D 0).const_mul e
  have Ct:HasDerivAt (fun z=>cos (θ z)) (-sin (θ x)*k) x:=(hasDerivAt_cos _).comp x C
  have St:HasDerivAt (fun z=>sin (θ z)) (cos (θ x)*k) x:=(hasDerivAt_sin _).comp x C
  rcases i with i|i
  · fin_cases i
    · simp [sphere,tangent,rotate]
      convert (Ct.mul R).sub (St.mul Y) using 1
      ring
    · simp [sphere,tangent,rotate]
      convert (St.mul R).add (Ct.mul Y) using 1
      ring
  · exact (D i.succ).const_mul e

theorem tangent_gram_expansion(e k t:ℝ)(y v:V5)(A:0<1-e^2*norm5 y):
    gram (tangent e k t y v) (tangent e k t y v)=
      k^2+2*k*e*(v 0*radius e y-radialJet e y v*y 0)+
      e^2*(norm5 v-k^2*transverse4 y)+(radialJet e y v)^2:=by
  rw [tangent,frame_gram]
  have H:(radius e y)^2=1-e^2*norm5 y:=Real.sq_sqrt A.le
  have E:(∑i:Fin 4,e*v i.succ*(e*v i.succ))=e^2*transverse4 v:=by
    unfold transverse4
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  rw [E,norm_split v]
  rw [norm_split y] at H
  linear_combination k^2*H

theorem actual_gram_expansion(e k:ℝ){θ:ℝ→ℝ}{y:ℝ→V5}{x:ℝ}{v:V5}
    (C:HasDerivAt θ k x)(D:∀i,HasDerivAt (fun z=>y z i) (v i) x)
    (A:0<1-e^2*norm5 (y x)):
    let U:V6:=fun i=>deriv (fun z=>sphere e θ y z i) x
    gram U U=k^2+2*k*e*(v 0*radius e (y x)-radialJet e (y x) v*y x 0)+
      e^2*(norm5 v-k^2*transverse4 (y x))+(radialJet e (y x) v)^2:=by
  dsimp only
  have T:(fun i=>deriv (fun z=>sphere e θ y z i) x)=tangent e k (θ x) (y x) v:=
    funext fun i=>(true_tangent e C D A i).deriv
  rw [T,tangent_gram_expansion e k (θ x) (y x) v A]

#print axioms sphere_unit
#print axioms true_tangent
#print axioms actual_gram_expansion
end AdS5CFT4.Perturbative.O6Sigma
