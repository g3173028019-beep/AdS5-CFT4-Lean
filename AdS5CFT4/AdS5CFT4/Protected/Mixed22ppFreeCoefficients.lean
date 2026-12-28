import AdS5CFT4.Protected.Mixed22ppRingMeasure
import AdS5CFT4.Protected.Traceless334Unit
import AdS5CFT4.Protected.Mixed22ppDoubleCrossLiteral

/-! All four distinct edge-structure coefficients of the free
22pp tensor with identical short and identical long insertions:
disconnected two pairs, one crossed line on each long-short side,
maximal double crossing, and one line on each of the four
long-short sides. These are normalized by the independently
measured two-point norms, before the Ward reduction. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial MeasureTheory
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def fullNorm22p(F:P N):ℂ:=Gaussian.inner (tTrace N 2) (tTrace N 2)*Gaussian.inner F F
def disconnected22p(F:P N):ℂ:=∫z:(Edge N→ℂ)×(Edge N→ℂ),
 (conj (eval z.1 (tTrace N 2))*eval z.1 (tTrace N 2))*(conj (eval z.2 F)*eval z.2 F)
 ∂(Gaussian.ensemble (Edge N)).prod (Gaussian.ensemble (Edge N))
def unitRing22p(F:P N):ℂ:=ring224p F/fullNorm22p F
def unitDoubleCross22p(F:P N):ℂ:=doubleCross22p F/fullNorm22p F

theorem actual_disconnected(F:P N):disconnected22p F=fullNorm22p F:=by
 unfold disconnected22p fullNorm22p Gaussian.inner
 exact integral_prod_mul (fun z:Edge N→ℂ=>conj (eval z (tTrace N 2))*eval z (tTrace N 2)) (fun z:Edge N→ℂ=>conj (eval z F)*eval z F)

lemma rankD_ne(hN:2≤N):(N:ℂ)^2-1≠0:=by
 have H:(2:ℝ)≤N:=by exact_mod_cast hN
 have E:(N:ℝ)^2-1≠0:=by nlinarith
 exact_mod_cast E

lemma fullNorm_ne(hN:2≤N)(F:P N)(hF:F≠0):fullNorm22p F≠0:=by
 unfold fullNorm22p
 rw [centered_norm2 (by omega : 0<N)]
 exact mul_ne_zero (mul_ne_zero (by norm_num) (rankD_ne hN)) (fun H=>hF ((Gaussian.inner_self_zero_iff _).mp H))

theorem unit_disconnected(hN:2≤N)(F:P N)(hF:F≠0):disconnected22p F/fullNorm22p F=1:=by
 rw [actual_disconnected,div_self (fullNorm_ne hN F hF)]

theorem unit_ring_general(hN:2≤N){p:ℕ}(F:P N)(hF:F≠0)(h:centerDeriv F=0)(hp:F.IsHomogeneous p):
 unitRing22p F=2*(p:ℂ)/((N:ℂ)^2-1):=by
 unfold unitRing22p fullNorm22p
 rw [actual_ring_homogeneous F h hp,centered_norm2 (by omega : 0<N)]
 have hn:Gaussian.inner F F≠0:=fun H=>hF ((Gaussian.inner_self_zero_iff _).mp H)
 field_simp [rankD_ne hN,hn] <;>ring

theorem unit_doublecross_general(hN:2≤N){p:ℕ}(F:P N)(hF:F≠0)(h:centerDeriv F=0)(hp:F.IsHomogeneous p)(hd:0<p):
 unitDoubleCross22p F=2*(p:ℂ)*(p-1)/((N:ℂ)^2-1):=by
 unfold unitDoubleCross22p fullNorm22p
 rw [actual_double_cross_homogeneous F h hp hd,centered_norm2 (by omega : 0<N)]
 have hn:Gaussian.inner F F≠0:=fun H=>hF ((Gaussian.inner_self_zero_iff _).mp H)
 field_simp [rankD_ne hN,hn] <;>ring

lemma tTrace4_ne(hN:2≤N):tTrace N 4≠0:=by
 have H:(2:ℝ)≤N:=by exact_mod_cast hN
 have D:0<(N:ℝ)^2-1:=by nlinarith
 have B:0<(N:ℝ)^4-6*(N:ℝ)^2+18:=by nlinarith [sq_nonneg ((N:ℝ)^2-3)]
 have P:0<4*((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18)/(N:ℝ)^2:=div_pos (mul_pos (mul_pos (by norm_num) D) B) (by positivity)
 intro E
 have K:=norm4_re (N:=N) (by omega)
 rw [suNorm,E] at K
 simp [Gaussian.inner_coeff] at K
 linarith

theorem ring_raw4(hN:2≤N):unitRing22p (tTrace N 4)=8/((N:ℂ)^2-1):=by
 rw [unit_ring_general hN _ (tTrace4_ne hN) (ground_tTrace N 4) (homogeneous_tTrace N 4)]
 norm_num
theorem ring_spo4(hN:4≤N):unitRing22p (spo4 N)=8/((N:ℂ)^2-1):=by
 rw [unit_ring_general (by omega) _ (nonzero_four hN) (ground_spo4 (by omega)) (homogeneous_spo4 N)]
 norm_num
theorem doublecross_raw4(hN:2≤N):unitDoubleCross22p (tTrace N 4)=24/((N:ℂ)^2-1):=by
 rw [unit_doublecross_general hN _ (tTrace4_ne hN) (ground_tTrace N 4) (homogeneous_tTrace N 4) (by norm_num)]
 norm_num
theorem doublecross_spo4(hN:4≤N):unitDoubleCross22p (spo4 N)=24/((N:ℂ)^2-1):=by
 rw [unit_doublecross_general (by omega) _ (nonzero_four hN) (ground_spo4 (by omega)) (homogeneous_spo4 N) (by norm_num)]
 norm_num

#print axioms actual_disconnected
#print axioms ring_raw4
#print axioms ring_spo4
#print axioms doublecross_raw4
#print axioms doublecross_spo4
end AdS5CFT4.Protected.OneBridge
