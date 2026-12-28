import AdS5CFT4.SUSY.CoulombSixLocalObstruction
/-! Arbitrary multiplicity, not only the literal six-leg case:
three freely selected different shifted legs r,s,t and two
unshifted comparison legs a,b. Genuine momentum conservation
and generic nonzero angle slope are retained. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombAll
open Finset Polynomial
open scoped BigOperators
variable {n:ℕ}
abbrev S (n:ℕ):=Fin n→Weyl
def coeff (v:S n) (r s t i:Fin n):ℂ:=
  (if i=r then bracket v s t else 0)+(if i=s then bracket v t r else 0)+
    (if i=t then bracket v r s else 0)
def shift (u v:S n)(r s t:Fin n)(ξ:Weyl)(z:ℂ):S n:=fun i a=>u i a+z*coeff v r s t i*ξ a

lemma indicator_sum (r:Fin n)(x:ℂ)(w:Fin n→ℂ):
    (∑i:Fin n,(if i=r then x else 0)*w i)=x*w r :=by
  classical
  rw [sum_eq_single r]
  · simp
  · intro b _ B; simp [B]
  · simp

lemma coeff_schouten (v:S n)(r s t:Fin n)(a:Fin 2):
    ∑i:Fin n,coeff v r s t i*v i a=0 :=by
  unfold coeff
  simp only [add_mul,sum_add_distrib,indicator_sum]
  fin_cases a <;>simp [bracket]<;>ring_nf<;>simp

theorem shift_momentum (u v:S n)(r s t:Fin n)(ξ:Weyl)(z:ℂ)(a d:Fin 2):
    totalP (shift u v r s t ξ z) v a d=totalP u v a d :=by
  unfold totalP momentum shift
  simp only [add_mul,sum_add_distrib]
  have E:(∑i:Fin n,z*coeff v r s t i*ξ a*v i d)=
      z*ξ a*(∑i:Fin n,coeff v r s t i*v i d) :=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [E,coeff_schouten,mul_zero,add_zero]

def slope (u v:S n)(r s t:Fin n)(ξ:Weyl)(i j:Fin n):ℂ:=
  coeff v r s t i*(ξ 0*u j 1-ξ 1*u j 0)+coeff v r s t j*(u i 0*ξ 1-u i 1*ξ 0)
theorem angle_affine (u v:S n)(r s t:Fin n)(ξ:Weyl)(z:ℂ)(i j:Fin n):
    bracket (shift u v r s t ξ z) i j=bracket u i j+z*slope u v r s t ξ i j :=by
  unfold bracket shift slope
  ring

theorem unchanged (u v:S n)(r s t a b:Fin n)(ξ:Weyl)(z:ℂ)
    (ha:a≠r∧a≠s∧a≠t)(hb:b≠r∧b≠s∧b≠t):
    bracket (shift u v r s t ξ z) a b=bracket u a b :=by
  rw [angle_affine]
  simp [slope,coeff,ha.1,ha.2.1,ha.2.2,hb.1,hb.2.1,hb.2.2]

theorem moving (u v:S n)(r s t:Fin n)(hr:r≠s)(ht:r≠t)(hs:s≠t)
    (U:bracket u r s≠0)(V:bracket v s t≠0∨bracket v t r≠0):
    ∃ξ:Weyl,slope u v r s t ξ r s≠0 :=by
  rcases V with V|V
  · refine ⟨u r,?_⟩
    have E:slope u v r s t (u r) r s=bracket v s t*bracket u r s:=by
      simp [slope,coeff,hr,ht,hs,Ne.symm hr,bracket]
      ring_nf <;> simp
    rw [E]
    exact mul_ne_zero V U
  · refine ⟨u s,?_⟩
    have E:slope u v r s t (u s) r s=bracket v t r*bracket u r s:=by
      simp [slope,coeff,hr,ht,hs,Ne.symm hr,bracket]
      ring_nf <;> simp
    rw [E]
    exact mul_ne_zero V U

#print axioms shift_momentum
#print axioms unchanged
#print axioms moving
end AdS5CFT4.SUSY.Ward.CoulombAll
