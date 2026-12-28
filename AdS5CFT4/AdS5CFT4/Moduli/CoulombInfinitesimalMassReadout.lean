import AdS5CFT4.Moduli.CoulombInfinitesimalRigidity
import AdS5CFT4.Moduli.CoulombDistanceGram
import AdS5CFT4.Moduli.D3MultiFluxKernels
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry.Infinitesimal
open StaticForce Multi Finset Module
open scoped BigOperators InnerProductSpace
variable {N:ℕ}

def shifted(x v:Positions N)(t:ℝ):Positions N:=fun a I=>x a I+t*v a I
lemma point_shift(x v:Positions N)(t:ℝ)(a:Fin N):point (shifted x v t) a=point x a+t • point v a:=by
 ext I
 simp [point,scalarCoordinates,shifted,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
theorem actual_mass_square_jet {g:ℝ}(gp:0<g)(x v:Positions N)(a b:Fin N):
 HasDerivAt (fun t:ℝ=>physicalMass g (shifted x v t) a b^2)
 (2*g^2*inner ℝ (point x b-point x a) (point v b-point v a)) 0:=by
 have E(t:ℝ):physicalMass g (shifted x v t) a b^2=
  g^2*transverseSq ((point x b-point x a)+t • (point v b-point v a)):=by
  rw [norm_point_mass gp,mul_pow,point_shift,point_shift,transverseSq_norm]
  have Q:point x b+t • point v b-(point x a+t • point v a)=(point x b-point x a)+t • (point v b-point v a):=by rw [smul_sub];abel
  rw [Q]
 simp_rw [E]
 have D:=(sq_directional (point x b-point x a) (point v b-point v a)).const_mul (g^2)
 rw [transverseDot_inner] at D
 convert D using 1 <;>ring

def stationaryMasses(g:ℝ)(x v:Positions N):Prop:=∀a b,deriv (fun t:ℝ=>physicalMass g (shifted x v t) a b^2) 0=0
theorem full_rank_mass_rigidity{g:ℝ}(gp:0<g)(x v:Positions N)(o:Fin N)(idx:Fin 6→Fin N)
 (full:((massGram g x o).submatrix idx idx).det≠0):
 stationaryMasses g x v ↔ ∃(A:D3Transverse→ₗ[ℝ] D3Transverse)(c:D3Transverse),
  (∀r s,inner ℝ (A r) s+inner ℝ r (A s)=0) ∧ ∀i,point v i=A (point x i)+c:=by
 constructor
 · intro stat
   let p:=centered x o
   let w:=centered v o
   have H(a b:Fin N):inner ℝ (p b-p a) (w b-w a)=0:=by
    have J:=(actual_mass_square_jet gp x v a b).deriv
    rw [stat a b] at J
    have Z:= (mul_eq_zero.mp J.symm).resolve_left (by positivity:2*g^2≠0)
    rw [show p b-p a=point x b-point x a by unfold p centered;abel,
        show w b-w a=point v b-point v a by unfold w centered;abel]
    exact Z
   have li:=detected_independent gp x o idx full
   have cd:Fintype.card (Fin 6)=Module.finrank ℝ D3Transverse:=by simp
   let b:=basisOfLinearIndependentOfCardEqFinrank li cd
   have B(i:Fin 6):b i=p (idx i):=by simp [b,p]
   obtain ⟨A,J,K⟩:=pair_motion_rigidity p w o (by simp [p,centered]) (by simp [w,centered]) b idx B H
   refine ⟨A,point v o-A (point x o),K,?_⟩
   intro i
   have E:=J i
   change A (point x i-point x o)=point v i-point v o at E
   rw [map_sub] at E
   calc
    _=(point v i-point v o)+point v o:=by abel
    _=A (point x i)-A (point x o)+point v o:=by rw [E]
    _=_:=by abel
 · rintro ⟨A,c,K,J⟩ a b
   rw [(actual_mass_square_jet gp x v a b).deriv,J b,J a]
   have E:A (point x b)+c-(A (point x a)+c)=A (point x b-point x a):=by rw [map_sub];abel
   rw [E]
   let z:=point x b-point x a
   have Z:=K z z
   rw [real_inner_comm z (A z)] at Z
   have T:inner ℝ z (A z)=0:=by linarith
   change 2*g^2*inner ℝ z (A z)=0
   rw [T,mul_zero]
#print axioms actual_mass_square_jet
#print axioms full_rank_mass_rigidity
end AdS5CFT4.Moduli.DistanceGeometry.Infinitesimal
