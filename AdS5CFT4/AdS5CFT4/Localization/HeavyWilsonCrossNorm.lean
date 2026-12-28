import AdS5CFT4.Localization.HeavyWilsonCrossSelection
/-! Unit-normalized two-local-state matrix element. The unmarked
occupied levels cancel from the actual Hilbert-space normalization;
one orbital transfer is the normalized oscillator Laguerre element
divided by N, with the true orientation sign. -/
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace AdS5CFT4.Localization.HeavyWilsonCross
open ChiralArbitrary ChiralSlater ChiralFermiNorm ChiralExcitedGram

def unitCross{N:ℕ}(a b:Fin N→ℕ)(t:ℝ):ℝ:=cross a b t/((N:ℝ)*sqrt (measuredNorm a*measuredNorm b))
theorem norm_split{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a)(k:Fin N):
    measuredNorm a=commonProduct a k*((a k).factorial:ℝ)/normProduct N:=by
  rw [measured_norm_exact _ A]
  unfold factorialProduct commonProduct
  rw [←prod_erase_mul univ (fun i:Fin N↦((a i).factorial:ℝ)) (mem_univ k)]
theorem common_same{N:ℕ}(a b:Fin N→ℕ)(k:Fin N)(C:∀i,i≠k→a i=b i):commonProduct a k=commonProduct b k:=by
  unfold commonProduct;apply prod_congr rfl;intro i I
  rw [C i (mem_erase.mp I).1]
theorem unit_replacement{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(B:Function.Injective b)
    (k:Fin N)(C:∀i,i≠k→a i=b i)(D:a k≠b k)(t:ℝ):
    unitCross a b t=hermiteGram (a k) (b k) t/((N:ℝ)*sqrt (((a k).factorial:ℝ)*((b k).factorial:ℝ))):=by
  unfold unitCross
  rw [actual_single_replacement A B k C D,norm_split _ A k,norm_split _ B k,←common_same a b k C]
  have Q:=common_pos a k
  have R:=normProduct_pos N
  have P:0<((a k).factorial:ℝ)*((b k).factorial:ℝ):=mul_pos (by exact_mod_cast Nat.factorial_pos (a k)) (by exact_mod_cast Nat.factorial_pos (b k))
  have E:commonProduct a k*(↑(a k).factorial)/normProduct N*(commonProduct a k*(↑(b k).factorial)/normProduct N)
    =(commonProduct a k/normProduct N)^2*(((a k).factorial:ℝ)*((b k).factorial:ℝ)):=by ring
  rw [E,sqrt_mul (sq_nonneg _),sqrt_sq (div_nonneg Q.le R.le)]
  have N0:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by have:=k.isLt;omega)
  field_simp [N0,Q.ne',R.ne',(sqrt_pos.mpr P).ne']
theorem unit_laguerre{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(B:Function.Injective b)
    (k:Fin N)(C:∀i,i≠k→a i=b i)(D:b k<a k)(t:ℝ):
    unitCross a b t=exp (t^2/2)*t^(a k-b k)*assoc (b k) (a k-b k) (t^2)*
      sqrt (((b k).factorial:ℝ)/((a k).factorial:ℝ))/(N:ℝ):=by
  rw [unit_replacement A B k C D.ne']
  have E:b k+(a k-b k)=a k:=by omega
  have T:=exact_gram (b k) (a k-b k) t
  unfold transfer at T
  rw [E,hermiteGram_comm] at T
  have P:0<((b k).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (b k)
  have Q:0<((a k).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (a k)
  have L := (div_eq_iff P.ne').mp T
  rw [L,sqrt_mul Q.le,sqrt_div P.le]
  have N0:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by have:=k.isLt;omega)
  field_simp [N0,P.ne',Q.ne',(sqrt_pos.mpr P).ne',(sqrt_pos.mpr Q).ne']
  rw [sq_sqrt P.le]
theorem permute_norm{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a)(p:Equiv.Perm (Fin N)):
    measuredNorm (a∘p)=measuredNorm a:=by rw [measured_norm_exact _ (A.comp p.injective),measured_norm_exact _ A,factorialProduct_permute]
theorem unit_right_permuted{N:ℕ}(a b:Fin N→ℕ)(B:Function.Injective b)(p:Equiv.Perm (Fin N))(t:ℝ):
    unitCross a (b∘p) t=eps p*unitCross a b t:=by
  unfold unitCross
  rw [permute_right,permute_norm _ B];ring
theorem unit_left_permuted{N:ℕ}(a b:Fin N→ℕ)(A:Function.Injective a)(p:Equiv.Perm (Fin N))(t:ℝ):
    unitCross (a∘p) b t=eps p*unitCross a b t:=by
  unfold unitCross
  rw [permute_left,permute_norm _ A];ring
#print axioms unit_replacement
#print axioms unit_laguerre
#print axioms unit_right_permuted
end AdS5CFT4.Localization.HeavyWilsonCross
