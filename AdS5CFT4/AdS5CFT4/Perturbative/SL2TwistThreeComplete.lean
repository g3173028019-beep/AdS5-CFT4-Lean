import AdS5CFT4.Perturbative.SL2TwistThreeSpectrum
/-! # Completeness of the actual cyclic homogeneous spin-six primary subspace.
A simultaneously translation-invariant three-scalar light-ray primary
has two line differences. At homogeneous degree six expand the general
seven coefficients. Actual cyclic symmetry imposes four independent
linear constraints. The three measured polynomials P,Q,T therefore
span the entire cyclic primary coefficient space, and their physical
mixing matrix has no other eigenvalues. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.TwistThree
open Finset
def hom6 (c:Fin 7→ℝ):Shape:=fun a b=>∑j:Fin 7,c j*a^(6-j.val)*b^j.val
theorem hom6_expand (c:Fin 7→ℝ) (a b:ℝ):
    hom6 c a b=c 0*a^6+c 1*a^5*b+c 2*a^4*b^2+c 3*a^3*b^3+
      c 4*a^2*b^4+c 5*a*b^5+c 6*b^6:=by
  simp [hom6,Fin.sum_univ_succ]
  ring
theorem actual_cyclic_span (c:Fin 7→ℝ) (C:∀a b,hom6 c a b=hom6 c b (-a-b)):
    ∃u v w:ℝ,hom6 c=combo u v w:=by
  have E0:=C 1 0
  have E1:=C 0 1
  have E2:=C 1 1
  have E3:=C 1 (-2)
  norm_num [hom6_expand] at E0 E1 E2 E3
  have H0:c 0=c 6:=by linarith
  have H1:c 1=6*c 6-c 5:=by linarith
  have H2:c 2=c 4-5*c 5+15*c 6:=by linarith
  have H3:c 3=2*c 4-5*c 5+10*c 6:=by linarith
  refine ⟨c 4/54-5*c 5/108+11*c 6/72,-c 4/27+5*c 5/54-c 6/18,
    -c 5/2+3*c 6/2,?_⟩
  funext a b
  rw [hom6_expand,H0,H1,H2,H3]
  unfold combo P Q T
  ring
theorem combo_cyclic (u v w a b:ℝ):combo u v w a b=combo u v w b (-a-b):=by
  unfold combo
  rw [←P_cyclic a b,←Q_cyclic a b,←T_cyclic a b]
theorem lift_translation (f:Shape) (x y z t:ℝ):lift f (x+t) (y+t) (z+t)=lift f x y z:=by
  unfold lift
  rw [show x+t-(y+t)=x-y by ring,show y+t-(z+t)=y-z by ring]
theorem actual_combo_independent (u v w:ℝ) (Z:∀a b,combo u v w a b=0):
    u=0∧v=0∧w=0:=by
  have E0:=Z 1 0
  have E1:=Z 1 1
  have E2:=Z 1 2
  norm_num [combo,P,Q,T] at E0 E1 E2
  exact ⟨by linarith,by linarith,by linarith⟩
theorem actual_primary_eigenvalues (c:Fin 7→ℝ)
    (C:∀a b,hom6 c a b=hom6 c b (-a-b)) (N:∃a b,hom6 c a b≠0) (γ:ℝ)
    (E:∀a b,cyclicH (hom6 c) a b=γ*hom6 c a b):
    γ=22/3∨γ=227/20:=by
  obtain ⟨u,v,w,H⟩:=actual_cyclic_span c C
  have M (a b:ℝ):combo ((1913/270)*u-(3283/2160)*v-γ*u)
    ((94/135)*u+(6263/540)*v-γ*v) ((227/20)*w-γ*w) a b=0:=by
    have K:=E a b
    rw [H,actual_mixing_matrix] at K
    calc
      _=combo ((1913/270)*u-(3283/2160)*v) ((94/135)*u+(6263/540)*v) ((227/20)*w) a b-
          γ*combo u v w a b:=by unfold combo;ring
      _=0:=sub_eq_zero.mpr K
  obtain ⟨E₀,E₁,E₂⟩:=actual_combo_independent _ _ _ M
  by_contra F
  have D₀:γ-22/3≠0:=sub_ne_zero.mpr (fun G=>F (Or.inl G))
  have D₁:γ-227/20≠0:=sub_ne_zero.mpr (fun G=>F (Or.inr G))
  have U:u*((γ-22/3)*(γ-227/20))=0:=by
    linear_combination ((6263/540)-γ)*E₀-(-3283/2160)*E₁
  have V:v*((γ-22/3)*(γ-227/20))=0:=by
    linear_combination ((1913/270)-γ)*E₁-(94/135)*E₀
  have W:w*(γ-227/20)=0:=by linear_combination -E₂
  have u0:u=0:=(mul_eq_zero.mp U).resolve_right (mul_ne_zero D₀ D₁)
  have v0:v=0:=(mul_eq_zero.mp V).resolve_right (mul_ne_zero D₀ D₁)
  have w0:w=0:=(mul_eq_zero.mp W).resolve_right D₁
  obtain ⟨a,b,N⟩:=N
  apply N
  rw [H,u0,v0,w0]
  simp [combo]
end AdS5CFT4.Perturbative.SL2.TwistThree
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_cyclic_span
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_primary_eigenvalues
