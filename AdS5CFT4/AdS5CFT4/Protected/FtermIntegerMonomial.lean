import AdS5CFT4.Perturbative.HolomorphicFtermVertex
noncomputable section
namespace AdS5CFT4.Protected.FtermBound
open Finset MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm
open scoped Classical
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
abbrev IP (F ι:Type*):=MvPolynomial (Coord F ι) ℤ
def genI(e:Gen F ι):IP F ι:=∑k:ι,(X (e.1.val.1,e.2.1,k)*X (e.1.val.2,k,e.2.2)-X (e.1.val.2,e.2.1,k)*X (e.1.val.1,k,e.2.2))
def lowI(e:Gen F ι)(P:IP F ι):IP F ι:=∑k:ι,(pderiv (e.1.val.2,k,e.2.2) (pderiv (e.1.val.1,e.2.1,k) P)-pderiv (e.1.val.1,k,e.2.2) (pderiv (e.1.val.2,e.2.1,k) P))
def HI(P:IP F ι):IP F ι:=∑e:Gen F ι,genI e*lowI e P
theorem actual_integer_action(P:IP F ι):map (Int.castRingHom ℂ) (HI P)=H (map (Int.castRingHom ℂ) P):=by
 simp only [HI,H,genI,gen,lowI,low,map_sum,map_sub,map_mul,map_X,pderiv_map]
def entryI(d e:Coord F ι→₀ℕ):ℤ:=(HI (monomial e 1)).coeff d
/-- Every row of the *original* normal-ordered Hamiltonian in the ambient monomial basis is integer. -/
theorem actual_integer_entry(d e:Coord F ι→₀ℕ):
 (H (monomial e (1:ℂ))).coeff d=(entryI d e:ℂ):=by
 have E:=actual_integer_action (monomial e (1:ℤ))
 rw [map_monomial,show (Int.castRingHom ℂ) 1=1 by norm_num] at E
 rw [←E,coeff_map];rfl
#print axioms actual_integer_action
#print axioms actual_integer_entry
end AdS5CFT4.Protected.FtermBound
