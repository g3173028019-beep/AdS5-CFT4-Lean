import AdS5CFT4.SUSY.MHVComponent
/-! Actual complex massless six-point holomorphic deformation.
Chen--Huang--Wen arXiv:1505.07093 §2.1 Eq.(2.5) with legs
1,2,6 (zero-based 0,1,5). The Schouten coefficients preserve
momentum, all angle brackets remain affine, and the MHV
denominator 01 can genuinely vary while 23 is fixed. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombSix
open AdS5CFT4.SUSY Finset
open scoped Classical BigOperators
abbrev S:=Fin 6→Weyl

def coeff (v:S) (i:Fin 6):ℂ :=
  if i=0 then bracket v 1 5 else if i=1 then bracket v 5 0 else if i=5 then bracket v 0 1 else 0
def shift (u v:S) (ξ:Weyl) (z:ℂ):S:=fun i a=>u i a+z*coeff v i*ξ a

lemma coeff_schouten (v:S) (a:Fin 2):∑i:Fin 6,coeff v i*v i a=0 := by
  fin_cases a <;>simp [coeff,Fin.sum_univ_succ,bracket] <;>ring

theorem shift_momentum (u v:S) (ξ:Weyl) (z:ℂ) (a d:Fin 2):
    totalP (shift u v ξ z) v a d=totalP u v a d := by
  unfold totalP momentum shift
  simp only [add_mul,sum_add_distrib]
  have E:(∑i:Fin 6,z*coeff v i*ξ a*v i d)=z*ξ a*(∑i:Fin 6,coeff v i*v i d) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [E,coeff_schouten,mul_zero,add_zero]

def affineSlope (u v:S) (ξ:Weyl) (i j:Fin 6):ℂ:=
  coeff v i*(ξ 0*u j 1-ξ 1*u j 0)+
    coeff v j*(u i 0*ξ 1-u i 1*ξ 0)

theorem angle_affine (u v:S) (ξ:Weyl) (z:ℂ) (i j:Fin 6):
    bracket (shift u v ξ z) i j=bracket u i j+z*affineSlope u v ξ i j := by
  unfold bracket shift affineSlope
  ring

theorem unshifted_23 (u v:S) (ξ:Weyl) (z:ℂ):
    bracket (shift u v ξ z) 2 3=bracket u 2 3 := by
  rw [angle_affine]
  simp [affineSlope,coeff]

theorem nonzero_slope_exists (u v:S)
    (H:bracket u 0 1≠0) (P:bracket v 1 5≠0∨bracket v 5 0≠0):
    ∃ξ:Weyl,affineSlope u v ξ 0 1≠0 := by
  rcases P with P|P
  · refine ⟨u 0,?_⟩
    have E:affineSlope u v (u 0) 0 1=bracket v 1 5*bracket u 0 1 := by
      norm_num [affineSlope,coeff,bracket] <;> ring_nf <;> simp
    rw [E]
    exact mul_ne_zero P H
  · refine ⟨u 1,?_⟩
    have E:affineSlope u v (u 1) 0 1=bracket v 5 0*bracket u 0 1 := by
      norm_num [affineSlope,coeff,bracket] <;> ring_nf <;> simp
    rw [E]
    exact mul_ne_zero P H

#print axioms shift_momentum
#print axioms angle_affine
#print axioms nonzero_slope_exists
end AdS5CFT4.SUSY.Ward.CoulombSix
