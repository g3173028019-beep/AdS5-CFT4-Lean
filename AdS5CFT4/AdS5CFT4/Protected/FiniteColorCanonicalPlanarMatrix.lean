import AdS5CFT4.Protected.FiniteColorPlanarHermitian
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv Matrix
open AdS5CFT4.SUSY.FullMixed (Label scalarPlanarMatrix scalarCoeffAct actual_scalar_planar_hermitian)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F] {n:ℕ}
def orbitIncidence(f:Fin n→F)(q p:P n):ℕ:=∑h:Stab f,if orbitConj h.val q=p then 1 else 0
lemma actual_orbit_incidence_sym(f:Fin n→F)(q p:P n):orbitIncidence f q p=orbitIncidence f p q:=by
 let e:Stab f≃Stab f:=⟨fun h=>h⁻¹,fun h=>h⁻¹,inv_inv,inv_inv⟩
 unfold orbitIncidence
 conv_rhs=>rw [←Equiv.sum_comp e]
 apply sum_congr rfl;intro h _
 change (if orbitConj h.val q=p then (1:ℕ) else 0)=(if orbitConj (h⁻¹:Stab f).val p=q then 1 else 0)
 have E:orbitConj h.val q=p↔orbitConj (h⁻¹:Stab f).val p=q:=by
   constructor
   · intro H;rw [←H];simp only [orbitConj_read,Subgroup.coe_inv];group
   · intro H;rw [←H];simp only [orbitConj_read,Subgroup.coe_inv];group
 by_cases H:orbitConj h.val q=p
 · simp only [if_pos H,if_pos (E.mp H)]
 · simp only [if_neg H,if_neg (fun J=>H (E.mpr J))]
def orbitCoefficientMatrix(f:Fin n→F):Matrix (P n) (P n) ℂ:=fun q p=>(Fintype.card (Stab f):ℂ)⁻¹*(orbitIncidence f q p:ℂ)
theorem actual_orbit_matrix_hermitian(f:Fin n→F):(orbitCoefficientMatrix f).IsHermitian:=by
 apply Matrix.IsHermitian.ext;intro q p
 change (starRingEnd ℂ) ((Fintype.card (Stab f):ℂ)⁻¹*(orbitIncidence f p q:ℂ))=(Fintype.card (Stab f):ℂ)⁻¹*(orbitIncidence f q p:ℂ)
 rw [map_mul,map_inv₀,map_natCast,map_natCast,actual_orbit_incidence_sym f p q]
theorem actual_orbit_matrix_read(f:Fin n→F)(v:P n→ℂ):orbitCoefficientMatrix f*ᵥv=orbitAverage f v:=by
 funext q
 unfold Matrix.mulVec dotProduct orbitCoefficientMatrix orbitIncidence orbitAverage
 simp_rw [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_assoc,sum_mul]
 rw [←mul_sum,sum_comm]
 apply congrArg (fun z:ℂ=>(Fintype.card (Stab f):ℂ)⁻¹*z)
 apply sum_congr rfl;intro h _
 rw [sum_eq_single (orbitConj h.val q)]
 · simp
 · intro p _ ne;simp [Ne.symm ne]
 · simp
theorem actual_orbit_matrix_idempotent(f:Fin n→F):orbitCoefficientMatrix f*orbitCoefficientMatrix f=orbitCoefficientMatrix f:=by
 apply Matrix.mulVec_injective;funext v
 rw [←Matrix.mulVec_mulVec]
 simp_rw [actual_orbit_matrix_read]
 exact actual_average_fixed f (orbitAverage f v) (actual_average_invariant f v)
variable {K m:ℕ}
def canonicalPlanarMatrix(a:Fin (m+2)→Label K 0):Matrix (P (m+2)) (P (m+2)) ℂ:=orbitCoefficientMatrix a*scalarPlanarMatrix m*orbitCoefficientMatrix a
theorem actual_canonical_matrix_hermitian(a:Fin (m+2)→Label K 0):(canonicalPlanarMatrix a).IsHermitian:=by
 unfold canonicalPlanarMatrix
 have H:=Matrix.isHermitian_conjTranspose_mul_mul (orbitCoefficientMatrix a) (actual_scalar_planar_hermitian m)
 rw [(actual_orbit_matrix_hermitian a).eq] at H
 exact H
theorem actual_canonical_matrix_read(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ):canonicalPlanarMatrix a*ᵥv=orbitAverage a (scalarCoeffAct true (orbitAverage a v)):=by
 unfold canonicalPlanarMatrix
 rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
 simp_rw [actual_orbit_matrix_read]
 rfl
lemma actual_canonical_matrix_left(a:Fin (m+2)→Label K 0):orbitCoefficientMatrix a*canonicalPlanarMatrix a=canonicalPlanarMatrix a:=by
 unfold canonicalPlanarMatrix
 rw [←Matrix.mul_assoc,←Matrix.mul_assoc,actual_orbit_matrix_idempotent]
lemma actual_canonical_matrix_right(a:Fin (m+2)→Label K 0):canonicalPlanarMatrix a*orbitCoefficientMatrix a=canonicalPlanarMatrix a:=by
 unfold canonicalPlanarMatrix
 rw [Matrix.mul_assoc,actual_orbit_matrix_idempotent]
#print axioms actual_orbit_matrix_hermitian
#print axioms actual_orbit_matrix_read
#print axioms actual_orbit_matrix_idempotent
#print axioms actual_canonical_matrix_hermitian
#print axioms actual_canonical_matrix_read
end AdS5CFT4.Protected.MultiFlavorJM
