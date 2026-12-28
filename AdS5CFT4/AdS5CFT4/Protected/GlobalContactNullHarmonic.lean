import AdS5CFT4.Protected.GlobalContactPrimaryFock
import Mathlib.RingTheory.MvPolynomial.Homogeneous
/-! The literal actual spatial polarization is a solid
homogeneous harmonic polynomial of degree j on R4.
The round S3 eigenvalue and normalizable Jacobi radial
equation are the independently verified GlobalKG inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open Finset MvPolynomial Complex

def lin(v:Vec):P (Fin 4):=∑i,C (v i)*X i
def solid(v:Vec)(j:ℕ):P (Fin 4):=lin v^j
lemma lin_eval(v:Vec)(x:Vec):eval x (lin v)=bil v x:=by simp [lin,bil]
theorem solid_eval(v:Vec)(j:ℕ)(x:Vec):eval x (solid v j)=bil v x^j:=by simp [solid,lin_eval]
lemma lin_deriv(v:Vec)(i:Fin 4):pderiv i (lin v)=C (v i):=by
 unfold lin
 simp [pderiv_C_mul,pderiv_X,Pi.single_apply]
theorem lin_homogeneous(v:Vec):(lin v).IsHomogeneous 1:=by
 unfold lin
 exact IsHomogeneous.sum _ _ _ (fun i _=>isHomogeneous_C_mul_X _ _)
theorem solid_homogeneous(v:Vec)(j:ℕ):(solid v j).IsHomogeneous j:=by
 unfold solid
 have H:((lin v)^j).IsHomogeneous (1*j):=(lin_homogeneous v).pow j
 simpa using H

lemma second(v:Vec)(i:Fin 4)(j:ℕ):
 pderiv i (pderiv i (solid v (j+2)))=
 ((j+2:ℕ):P (Fin 4))*((j+1:ℕ):P (Fin 4))*lin v^j*C (v i)^2:=by
 unfold solid
 rw [pderiv_pow,lin_deriv]
 simp only [show j+2-1=j+1 by omega,pderiv_mul,pderiv_C,pderiv_pow,lin_deriv,
   Nat.add_one_sub_one,mul_zero,add_zero]
 have Z:pderiv i ((j+2:ℕ):P (Fin 4))=0:=by
   rw [show ((j+2:ℕ):P (Fin 4))=C ((j+2:ℕ):ℂ) by exact (map_natCast C (j+2)).symm]
   simp
 rw [Z,zero_mul,zero_add]
 ring

theorem solid_harmonic(v:Vec)(j:ℕ)(hv:bil v v=0):
 (∑i:Fin 4,pderiv i (pderiv i (solid v j)))=0:=by
 rcases j with _|j
 · simp [solid]
 rcases j with _|j
 · simp [solid,lin_deriv]
 simp_rw [second,←mul_sum]
 have H:(∑i:Fin 4,(C (v i):P (Fin 4))^2)=0:=by
   simp_rw [←map_pow,←map_sum]
   have E:(∑i:Fin 4,v i^2)=0:=by simpa [bil,pow_two] using hv
   rw [E,map_zero]
 rw [H,mul_zero]

def unitAxis:Vec:=![1,0,0,0]
theorem true_nonzero_harmonic(j:ℕ):solid nullV j≠0:=by
 intro H
 have J:=congrArg (eval unitAxis) H
 rw [solid_eval,show bil nullV unitAxis=1 by norm_num [bil,nullV,unitAxis,Fin.sum_univ_succ],one_pow,map_zero] at J
 norm_num at J

#print axioms solid_homogeneous
#print axioms solid_harmonic
#print axioms true_nonzero_harmonic
end AdS5CFT4.Protected.GlobalContactSpin
