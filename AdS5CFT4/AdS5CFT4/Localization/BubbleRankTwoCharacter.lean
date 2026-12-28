import AdS5CFT4.Localization.BubbleResolution
import Mathlib.Algebra.Polynomial.Laurent
/-! # First non-minuscule double-fundamental magnetic sector, arbitrary N
Source: Gomis--Okuda--Pestun arXiv:1105.2568, general U(N) ADHM character
equation (7.10), invariant data and quotient (7.11--17), fixed point
weight prescription (7.54),(7.59). The integer lift B=(2,0,...,0),
v=(1,1,0,...,0) yields precisely one k-space character of weight 1.
The common trace-free shift subtracts 2/N from all integer labels;
the invariant ADHM weight differences are unchanged.

The selected resolution corresponds to a fused two-minuscule line.
Its multiplicities must not be assigned to the isolated irreducible
symmetric representation without the exterior subtraction. -/
noncomputable section
open Finset LaurentPolynomial
namespace AdS5CFT4.Localization.BubbleRankTwo

def charge{N:ℕ}(i j:Fin N)(k:Fin N):ℤ:=
    (if k=i then 1 else 0)+(if k=j then 1 else 0)

def character{N:ℕ}(w:Fin N→ℤ):LaurentPolynomial ℤ:=∑k:Fin N,T (w k)

theorem char_double{N:ℕ}(i:Fin N):
    character (charge i i)=(N:LaurentPolynomial ℤ)+(T 2-1):=by
  unfold character charge
  have E(k:Fin N):T ((if k=i then 1 else 0)+(if k=i then 1 else 0))=
      (1:LaurentPolynomial ℤ)+(if k=i then T 2-1 else 0):=by split <;>simp_all [LaurentPolynomial.T_zero]
  simp_rw [E,sum_add_distrib]
  simp

theorem char_pair{N:ℕ}(i j:Fin N)(I:i ≠ j):
    character (charge i j)=(N:LaurentPolynomial ℤ)+2*(T 1-1):=by
  unfold character charge
  have E(k:Fin N):T ((if k=i then 1 else 0)+(if k=j then 1 else 0))=
      (1:LaurentPolynomial ℤ)+(if k=i then T 1-1 else 0)+(if k=j then T 1-1 else 0):=by
    by_cases A:k=i
    · by_cases B:k=j
      · exact (I (A.symm.trans B)).elim
      · simp [A,B,I]
    · by_cases B:k=j <;>simp [A,B,I.symm,LaurentPolynomial.T_zero]
  simp_rw [E,sum_add_distrib]
  simp
  ring

def Kfactor:LaurentPolynomial ℤ:=T 1+T (-1)-2

theorem Kfactor_ne:Kfactor≠0:=by
  intro H
  have J:=congrArg (fun f:LaurentPolynomial ℤ↦f.coeff (1:ℤ)) H
  unfold Kfactor at J
  have E:(2:LaurentPolynomial ℤ)=C (2:ℤ):=by simp
  rw [E,AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_add] at J
  change (T (1:ℤ):LaurentPolynomial ℤ).coeff 1+(T (-1:ℤ):LaurentPolynomial ℤ).coeff 1-(C (2:ℤ)).coeff 1=0 at J
  have A:(T (1:ℤ):LaurentPolynomial ℤ).coeff 1=1:=by
    rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_pos (rfl:(1:ℤ)=1)]
  have B:(T (-1:ℤ):LaurentPolynomial ℤ).coeff 1=0:=by
    rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_neg (by decide:(-1:ℤ)≠1)]
  have C0:(C (2:ℤ)).coeff 1=0:=by rw [C_apply,if_neg (by decide:(1:ℤ)≠0)]
  rw [A,B,C0] at J
  omega

theorem factor_shift:Kfactor*T (1:ℤ)=T 2+1-2*T 1:=by
  unfold Kfactor
  rw [sub_mul,add_mul,←LaurentPolynomial.T_add,←LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

theorem ADHM_character_unique{N:ℕ}(i a b:Fin N)(A:a ≠ b)(K:LaurentPolynomial ℤ)
    (E:character (charge i i)=character (charge a b)+Kfactor*K):K=T 1:=by
  apply mul_left_cancel₀ Kfactor_ne
  rw [char_double i,char_pair a b A] at E
  rw [factor_shift]
  linear_combination -E

/-- If an actual screened integer coweight preserves total charge two
and strictly decreases its Euclidean norm squared from four, then
every remaining integer entry is 0 or 1. This does not assume a
specific orbit count or any majorization convention. -/
theorem screened_entries{N:ℕ}(v:Fin N→ℤ)(S:∑i:Fin N,v i=2)
    (H:∑i:Fin N,(v i)^2 < 4):∀i:Fin N,v i=0 ∨ v i=1:=by
  intro i
  have P(j:Fin N):0≤(v j)^2-v j:=by
    by_cases A:v j≤0
    · nlinarith
    · have B:1≤v j:=by omega
      nlinarith [mul_nonneg (show 0≤v j by omega) (show 0≤v j-1 by omega)]
  have Q:(v i)^2-v i≤∑j:Fin N,((v j)^2-v j):=single_le_sum (fun j _↦P j) (mem_univ i)
  rw [sum_sub_distrib,S] at Q
  by_contra D
  push_neg at D
  have L:v i≤ -1 ∨ 2≤v i:=by omega
  rcases L with L|L
  · nlinarith [mul_nonneg (show 0≤ -1-v i by omega) (show 0≤2-v i by omega)]
  · nlinarith [mul_nonneg (show 0≤v i-2 by omega) (show 0≤v i+1 by omega)]

theorem screened_count{N:ℕ}(v:Fin N→ℤ)(S:∑i:Fin N,v i=2)(H:∑i:Fin N,(v i)^2 < 4):
    ((univ:Finset (Fin N)).filter (fun i↦v i=1)).card=2:=by
  have A:=screened_entries v S H
  have E(i:Fin N):v i=if v i=1 then 1 else 0:=by rcases A i with E|E <;> simp [E]
  have J:(∑i:Fin N,v i)=∑i:Fin N,if v i=1 then (1:ℤ) else 0:=sum_congr rfl (fun i _↦E i)
  rw [J,←sum_filter] at S
  have Hc:(((univ:Finset (Fin N)).filter (fun i↦v i=1)).card:ℤ)=2:=by simpa using S
  exact_mod_cast Hc

/-- Source consistency example, SU(2) p=4,q=0: in the original
character equation with extreme weights ±2 the three nodes of the
quiver have respective multiplicities 1,2,1. Thus the total ADHM
dimension is four rather than the count of three distinct nodes. -/
theorem source_p4_q0(K:LaurentPolynomial ℤ)(H:T 2+T (-2)-2=Kfactor*K):
    K=T 1+2+T (-1):=by
  have E:Kfactor*(T 1+2+T (-1))=T 2+T (-2)-2:=by
    unfold Kfactor
    have A:(T (1:ℤ):LaurentPolynomial ℤ)*T (-1)=1:=by rw [←LaurentPolynomial.T_add];norm_num [LaurentPolynomial.T_zero]
    have B:(T (1:ℤ):LaurentPolynomial ℤ)*T 1=T 2:=by rw [←LaurentPolynomial.T_add];norm_num
    have C:(T (-1:ℤ):LaurentPolynomial ℤ)*T (-1)=T (-2):=by rw [←LaurentPolynomial.T_add];norm_num
    calc
      _=(T (1:ℤ):LaurentPolynomial ℤ)*T 1+2*(T 1*T (-1))+T (-1)*T (-1)-4:=by ring
      _=_:=by rw [A,B,C];ring
  apply mul_left_cancel₀ Kfactor_ne
  rw [←H,E]

#print axioms source_p4_q0

#print axioms ADHM_character_unique
#print axioms screened_count
end AdS5CFT4.Localization.BubbleRankTwo
