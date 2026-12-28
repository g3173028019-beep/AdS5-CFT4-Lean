import AdS5CFT4.Localization.JacobiRankPolyDeriv
/-! # Exact first/second t derivatives of the original rank polynomial coefficient -/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.JacobiRank

def numeratorF(m:ℕ)(t:ℝ):ℝ[X]:=(P t)^(m+2)*V (m+4:ℝ) t
def numeratorF1(m:ℕ)(t:ℝ):ℝ[X]:=(P t)^(m+1)*F1 (m+4:ℝ) t
def numeratorF2(m:ℕ)(t:ℝ):ℝ[X]:=(P t)^m*F2 (m+4:ℝ) t

theorem F1_deriv(N t:ℝ):PD (F1 N)
    (C (N-2)*Ptt*V N t+C (N-1)*Pt t*Vt N t+P t*Vtt N t) t:=by
  unfold F1
  have A:=pd_mul (pd_mul (pd_const (C (N-2)) t) (Pt_deriv t)) (V_deriv N t)
  have B:=pd_mul (P_deriv t) (Vt_deriv N t)
  convert pd_add A B using 1
  simp only [zero_mul,zero_add]
  apply Polynomial.funext
  intro x
  simp only [eval_mul,eval_add,eval_C]
  ring

theorem numeratorF_D(m:ℕ)(t:ℝ):PD (numeratorF m) (numeratorF1 m t) t:=by
  unfold numeratorF numeratorF1 F1
  convert pd_mul (pd_pow (P_deriv t) (m+1)) (V_deriv (m+4:ℝ) t) using 1
  apply Polynomial.funext
  intro x
  simp only [eval_mul,eval_pow,eval_add,eval_C,Nat.cast_add,Nat.cast_ofNat,pow_succ]
  ring

theorem numeratorF1_D(m:ℕ)(t:ℝ):PD (numeratorF1 m) (numeratorF2 m t) t:=by
  unfold numeratorF1 numeratorF2
  convert pd_mul (pd_pow (P_deriv t) m) (F1_deriv (m+4:ℝ) t) using 1
  unfold F1 F2
  apply Polynomial.funext
  intro x
  simp only [eval_mul,eval_pow,eval_add,eval_C,pow_succ]
  ring
#print axioms numeratorF_D
#print axioms numeratorF1_D
end AdS5CFT4.Localization.JacobiRank
