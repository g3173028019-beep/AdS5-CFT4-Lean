import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
noncomputable section
namespace AdS5CFT4.Protected.FtermIntegerSpectral
open Finset Polynomial
open scoped Classical
variable {κ:Type*} [Fintype κ]
lemma actual_integer_trailing_norm(P:ℤ[X])(h0:P.map (Int.castRingHom ℂ)≠0):
 1≤‖(P.map (Int.castRingHom ℂ)).trailingCoeff‖:=by
 let Q:=P.map (Int.castRingHom ℂ)
 let z:=P.coeff Q.natTrailingDegree
 have E:Q.trailingCoeff=(z:ℂ):=by
  change Q.coeff Q.natTrailingDegree=(z:ℂ)
  unfold Q z;rw [Polynomial.coeff_map];rfl
 have Z:z≠0:=by intro hz;apply trailingCoeff_ne_zero.mpr h0;change Q.trailingCoeff=0;rw [E,hz];norm_num
 change 1≤‖Q.trailingCoeff‖
 rw [E,Complex.norm_intCast]
 by_cases h:0≤z
 · rw [abs_of_nonneg (show 0≤(z:ℝ) by exact_mod_cast h)]
   exact_mod_cast (show (1:ℤ)≤z by omega)
 · have hz:z<0:=lt_of_not_ge h
   rw [abs_of_neg (show (z:ℝ)<0 by exact_mod_cast hz)]
   exact_mod_cast (show (1:ℤ)≤ -z by omega)
lemma trailing_product(s:Finset κ)(f:κ→ℂ[X]):(∏i∈s,f i).trailingCoeff=∏i∈s,(f i).trailingCoeff:=by
 induction s using Finset.induction_on with
 | empty=>simp [Polynomial.trailingCoeff] <;>norm_num
 | insert i s h IH=>simp [h,Polynomial.trailingCoeff_mul,IH]
lemma linear_trailing_norm(x:ℝ)(hx:0≤x):‖((X-C (x:ℂ)):ℂ[X]).trailingCoeff‖=if x=0 then 1 else x:=by
 by_cases h:x=0
 · subst x
   have T:(X:ℂ[X]).trailingCoeff=1:=by simpa using (Polynomial.trailingCoeff_X_pow (R:=ℂ) 1)
   simp [T]; change ‖((1:ℝ):ℂ)‖=1; rw [Complex.norm_real];norm_num
 · have H:(x:ℂ)≠0:=by exact_mod_cast h
   have E:((X-C (x:ℂ)):ℂ[X]).coeff 0≠0:=by simp [H]
   rw [trailingCoeff_eq_coeff_zero E,if_neg h]
   simp [Complex.norm_real,Real.norm_of_nonneg hx]
def posFactor(x:ℝ):ℝ:=if x=0 then 1 else x
theorem actual_positive_product(P:ℤ[X])(lam:κ→ℝ)(hlam:∀i,0≤lam i)
 (actual_split:P.map (Int.castRingHom ℂ)=∏i:κ,(X-C (lam i:ℂ))):
 1≤∏i:κ,posFactor (lam i):=by
 have H:P.map (Int.castRingHom ℂ)≠0:=by rw [actual_split];exact Finset.prod_ne_zero_iff.mpr (fun i _=>X_sub_C_ne_zero _)
 have E:=actual_integer_trailing_norm P H
 rw [actual_split,trailing_product] at E
 have Q (s:Finset κ)(g:κ→ℂ):‖∏i∈s,g i‖=∏i∈s,‖g i‖:=by
  induction s using Finset.induction_on with
  | empty=>simp;change ‖((1:ℝ):ℂ)‖=1;rw [Complex.norm_real];norm_num
  | insert i s h IH=>simp only [prod_insert h,Complex.norm_mul,IH]
 rw [Q] at E
 simpa only [linear_trailing_norm _ (hlam _),posFactor] using E
/-- Exact arithmetic spectral bound for full integer factorization, including arbitrary null multiplicity. -/
theorem actual_finite_rank_gap(P:ℤ[X])(lam:κ→ℝ)(hlam:∀i,0≤lam i)(M:ℝ)(M1:1≤M)(hM:∀i,lam i≤M)
 (actual_split:P.map (Int.castRingHom ℂ)=∏i:κ,(X-C (lam i:ℂ)))(j:κ)(hj:0<lam j):
 1≤M^(Fintype.card κ-1)*lam j:=by
 let f:κ→ℝ:=fun i=>posFactor (lam i)
 have B:=actual_positive_product P lam hlam actual_split
 have A:(∏i∈(univ:Finset κ).erase j,f i)≤M^(Fintype.card κ-1):=by
  calc
   _≤∏i∈(univ:Finset κ).erase j,M:=prod_le_prod₀ (fun i _=>by dsimp [f,posFactor];split_ifs <;> first | exact hlam i | norm_num) (fun i _=>by dsimp [f,posFactor];split_ifs <;> first | exact M1 | exact hM i)
   _=_:=by simp [card_erase_of_mem (mem_univ j)]
 have V:f j=lam j:=by simp [f,posFactor,hj.ne']
 calc
  1≤∏i:κ,f i:=B
  _=(∏i∈(univ:Finset κ).erase j,f i)*lam j:=by rw [←V];exact (prod_erase_mul _ _ (mem_univ j)).symm
  _≤_:=mul_le_mul_of_nonneg_right A hj.le
#print axioms actual_integer_trailing_norm
#print axioms actual_positive_product
#print axioms actual_finite_rank_gap
end AdS5CFT4.Protected.FtermIntegerSpectral
