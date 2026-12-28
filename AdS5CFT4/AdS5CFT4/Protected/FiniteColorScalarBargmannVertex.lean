import AdS5CFT4.Protected.FiniteColorScalarBargmannRead
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed
open AdS5CFT4.SUSY.SL2Finite (Ix color)
open scoped Classical BigOperators
variable {K N:ℕ}
def scalarPolyContract (a b c d:Fin K)(v:ScalarPoly K N):ScalarPoly K N:=
 ∑r:Ix N,∑s:Ix N,∑p:Ix N,∑q:Ix N,color r s p q • (X (a,r)*X (b,s)*pderiv (d,q) (pderiv (c,p) v))
lemma actual_scalar_poly_contract(a b c d:Label K 0)(x:Mix K 0 N):
 scalarBargmannRead K N (contract color (Cmat a) (Cmat b) (Amat c) (Amat d) x)=
 scalarPolyContract (scalarFlavor a) (scalarFlavor b) (scalarFlavor c) (scalarFlavor d) (scalarBargmannRead K N x):=by
 simp only [contract,scalarPolyContract,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Cmat,Amat,Module.End.mul_apply,scalar_bargmann_mode_create,scalar_bargmann_mode_remove,mul_assoc]
lemma scalar_density_sum(hN:0<N)(v:LPair K 0)(f:LPair K 0→ScalarPoly K N):
 (∑u:LPair K 0,((-1/(2*(N:ℂ)))*scalarPairDensity K u v) • f u)=-(N:ℂ)⁻¹ • (f v-f (v.2,v.1)):=by
 have NZ:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have C:(-1/(2*(N:ℂ)))*2=-(N:ℂ)⁻¹:=by field_simp [NZ] <;> ring
 have D(w:LPair K 0):(∑u:LPair K 0,((-1/(2*(N:ℂ)))*(if u=w then (2:ℂ) else 0)) • f u)=-(N:ℂ)⁻¹ • f w:=by
   rw [sum_eq_single w]
   · rw [if_pos rfl,C]
   · intro u _ h;simp [h]
   · simp
 simp_rw [scalarPairDensity,mul_sub,sub_smul,sum_sub_distrib]
 rw [D,D,←smul_sub]
def scalarFlavorEq(K:ℕ):Fin K≃Label K 0 where
 toFun:=Sum.inl
 invFun:=scalarFlavor
 left_inv:=fun _=>rfl
 right_inv:=scalar_flavor_read
theorem actual_scalar_H_raw(hN:0<N)(x:Mix K 0 N):
 scalarBargmannRead K N (H (scalarPairDensity K) x)=-(N:ℂ)⁻¹ • (∑a:Fin K,∑b:Fin K,(scalarPolyContract a b a b (scalarBargmannRead K N x)-scalarPolyContract b a a b (scalarBargmannRead K N x))):=by
 rw [by_letters]
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,actual_scalar_poly_contract]
 rw [sum_comm]
 simp_rw [scalar_density_sum hN,←smul_sum]
 congr 1
 rw [←Equiv.sum_comp (Equiv.prodCongr (scalarFlavorEq K) (scalarFlavorEq K)),Fintype.sum_prod_type]
 rfl
#print axioms actual_scalar_poly_contract
#print axioms actual_scalar_H_raw
end AdS5CFT4.Protected.MultiFlavorJM
