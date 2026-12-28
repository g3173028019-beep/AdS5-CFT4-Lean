import AdS5CFT4.Moduli.D3PolygonRootFilter
import AdS5CFT4.Moduli.D3CoulombMoments
/-! Actual six-real-scalar coordinates of a finite complex polygon.
All lower polarized power sums, even with non-null polarizations,
are exactly phase-blind. The first holomorphic degree n is not. -/
noncomputable section
open Complex Finset Matrix AdS5CFT4.Moduli.Multipoles
open scoped ComplexConjugate BigOperators
namespace AdS5CFT4.Moduli.Polygon
def coord(z:ℂ):RealSix:=![z.re,z.im,0,0,0,0]
def ringPos(n:ℕ)(ρ:ℝ)(u:ℂ):Positions n:=fun a=>coord (point n ρ u a)
def pPlus(q:Polar):ℂ:=(q 0-I*q 1)/2
def pMinus(q:Polar):ℂ:=(q 0+I*q 1)/2
lemma polar_complex(q:Polar)(z:ℂ):
 polarRoot q (coord z)=pPlus q*z+pMinus q*conj z:=by
 simp only [polarRoot,coord,Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Complex.ofReal_zero,mul_zero,add_zero]
 rw [show (Fin.succ (0:Fin 5):Fin 6)=1 by decide]
 unfold pPlus pMinus
 rw [Complex.re_eq_add_conj,Complex.im_eq_sub_conj]
 have hI:Complex.I≠0:=Complex.I_ne_zero
 field_simp
 linear_combination (q 1*(z-conj z))*Complex.I_sq
lemma lower_polar_sum(n:ℕ)(hn:0<n)(ρ:ℝ)(u v:ℂ)(hu:u*conj u=1)(hv:v*conj v=1)
 (q:Polar)(k:ℕ)(hk:k<n):
 (∑a:Fin n,polarRoot q (ringPos n ρ u a)^k)=
 ∑a:Fin n,polarRoot q (ringPos n ρ v a)^k:=by
 simp only [ringPos,polar_complex,add_pow]
 rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ)]
 apply Finset.sum_congr rfl
 intro r hr
 have hrk:r≤k:=by have E:=Finset.mem_range.mp hr;omega
 have h1:r<n:=by omega
 have h2:k-r<n:=by omega
 have E(w:ℂ)(a:Fin n):
    (pPlus q*point n ρ w a)^r*(pMinus q*conj (point n ρ w a))^(k-r)*(k.choose r:ℂ)=
    (pPlus q^r*pMinus q^(k-r)*(k.choose r:ℂ))*
      ((point n ρ w a)^r*(conj (point n ρ w a))^(k-r)):=by
  rw [mul_pow,mul_pow];ring
 simp only [E,←Finset.mul_sum,finite_mixed_moment n hn ρ u hu r (k-r) h1 h2,
   finite_mixed_moment n hn ρ v hv r (k-r) h1 h2]
def pole:Polar:=![1,I,0,0,0,0]
lemma pole_null:qsq pole=0:=by
 norm_num [qsq,pole,Fin.sum_univ_succ,Complex.I_sq]
lemma pole_coord(z:ℂ):polarRoot pole (coord z)=z:=by
 rw [polar_complex]
 norm_num [pPlus,pMinus,pole,Complex.I_mul_I]
lemma top_pole_sum(n:ℕ)(hn:0<n)(ρ:ℝ)(u:ℂ):
 (∑a:Fin n,polarRoot pole (ringPos n ρ u a)^n)=(n:ℂ)*(ρ:ℂ)^n*u^n:=by
 simpa only [ringPos,pole_coord] using top_holomorphic_moment n hn ρ u
def bothPos(n:ℕ)(ρ R:ℝ)(u:ℂ):Positions (n+n):=
 Fin.addCases (ringPos n ρ 1) (ringPos n R u)
theorem low_actual_vev(n:ℕ)(hn:0<n)(ρ R:ℝ)(q:Polar)(k:ℕ)(hk:k<n):
 vev q (diagonalScalars (bothPos n ρ R 1)) k=
 vev q (diagonalScalars (bothPos n ρ R (halfPhase n))) k:=by
 rw [diagonal_vev,diagonal_vev]
 simp only [bothPos,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right]
 rw [lower_polar_sum n hn R 1 (halfPhase n) (by simp) (half_unit n hn) q k hk]
theorem top_actual_vev(n:ℕ)(hn:0<n)(ρ R:ℝ):
 vev pole (diagonalScalars (bothPos n ρ R 1)) n=
    (n:ℂ)*(ρ:ℂ)^n+(n:ℂ)*(R:ℂ)^n ∧
 vev pole (diagonalScalars (bothPos n ρ R (halfPhase n))) n=
    (n:ℂ)*(ρ:ℂ)^n-(n:ℂ)*(R:ℂ)^n:=by
 simp only [diagonal_vev,bothPos,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,
  top_pole_sum n hn,one_pow,mul_one,half_pow n hn,mul_neg,sub_eq_add_neg]
 trivial
theorem top_actual_distinct(n:ℕ)(hn:0<n)(ρ R:ℝ)(hR:0<R):
 ¬GaugeEquivalent (diagonalScalars (bothPos n ρ R 1))
      (diagonalScalars (bothPos n ρ R (halfPhase n))) :=by
 intro g
 have E:=gauge_vev g pole n
 have ⟨A,B⟩:=top_actual_vev n hn ρ R
 rw [A,B] at E
 have h:0<(n:ℝ)*R^n:=mul_pos (by exact_mod_cast hn) (pow_pos hR _)
 have EE:(n:ℝ)*ρ^n+(n:ℝ)*R^n=(n:ℝ)*ρ^n-(n:ℝ)*R^n:=by exact_mod_cast E
 linarith
#print axioms low_actual_vev
#print axioms top_actual_vev
#print axioms top_actual_distinct
end AdS5CFT4.Moduli.Polygon
