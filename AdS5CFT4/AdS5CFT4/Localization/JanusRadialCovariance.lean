import AdS5CFT4.Localization.JanusRadialPolynomial
/-! Actual connected polar source correlations. The same-side
Laguerre basis is orthogonal in each positive Gaussian, but not
necessarily in the mixed Janus Gaussian. Compute the first
nontrivial unequal-charge covariance from the original finite
rank moments. -/
open Polynomial Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.JanusRadialCorrelation
open TTStarRadialMeasure TTStarLaguerreTower

def cov{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(p q:ℂ[X]):ℂ:=
  read N0 B (p*q)-read N0 B p*read N0 B q
lemma read_one{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re):read N0 B 1=1:=by
  simpa [rising] using read_power N0 B 0
lemma cov_comm{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(p q:ℂ[X]):
    cov N0 B p q=cov N0 B q p:=by unfold cov;rw [mul_comm p q,mul_comm _ (read N0 B q)]
lemma cov_add_left{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(p q r:ℂ[X]):
    cov N0 B (p+q) r=cov N0 B p r+cov N0 B q r:=by
  unfold cov;rw [add_mul,map_add,map_add];ring
lemma cov_sub_left{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(p q r:ℂ[X]):
    cov N0 B (p-q) r=cov N0 B p r-cov N0 B q r:=by
  unfold cov;rw [sub_mul,map_sub,map_sub];ring
lemma cov_smul_left{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(c:ℂ)(p q:ℂ[X]):
    cov N0 B (c •p) q=c*cov N0 B p q:=by
  unfold cov;rw [smul_mul_assoc,map_smul,map_smul];simp only [smul_eq_mul];ring
lemma cov_const_left{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(c:ℂ)(p:ℂ[X]):
    cov N0 B (C c) p=0:=by
  rw [show C c=c •(1:ℂ[X]) by rw [Polynomial.smul_eq_C_mul,mul_one],cov_smul_left]
  unfold cov
  rw [one_mul,read_one,one_mul,sub_self,mul_zero]
lemma cov_sub_right{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(p q r:ℂ[X]):
    cov N0 B p (q-r)=cov N0 B p q-cov N0 B p r:=by
  unfold cov;rw [mul_sub,map_sub,map_sub];ring
lemma cov_smul_right{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(c:ℂ)(p q:ℂ[X]):
    cov N0 B p (c •q)=c*cov N0 B p q:=by
  rw [cov_comm N0 B p (c •q),cov_smul_left,cov_comm N0 B q p]
lemma cov_const_right{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(c:ℂ)(p:ℂ[X]):
    cov N0 B p (C c)=0:=by rw [cov_comm N0 B,cov_const_left]

lemma side_one(N:ℕ)(y:ℝ):
    sidePoly N 1 y=(y:ℂ) •(X:ℂ[X])-C (α N):=by
  apply Polynomial.funext;intro x
  rw [side_eval]
  simp [P,eval_mul,eval_sub,α]
lemma side_two(N:ℕ)(y:ℝ):
    sidePoly N 2 y=(y:ℂ)^2 •(X:ℂ[X])^2-(2*(α N+1)*(y:ℂ)) •X+C (α N*(α N+1)):=by
  apply Polynomial.funext;intro x
  rw [side_eval]
  have H:P (shape N) 1=X-C (shape N):=by simp [P]
  rw [P,H]
  simp [eval_mul,eval_sub,α]
  ring

lemma read_first{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re):
    read N0 B (X:ℂ[X])=α N/b:=by
  simpa [rising,α] using read_power N0 B 1
lemma read_second{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re):
    read N0 B ((X:ℂ[X])^2)=α N*(α N+1)/b^2:=by
  rw [read_power]
  simp [rising,Finset.prod_range_succ,α]
lemma read_third{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re):
    read N0 B ((X:ℂ[X])^3)=α N*(α N+1)*(α N+2)/b^3:=by
  rw [read_power]
  simp [rising,Finset.prod_range_succ,α]
lemma cov11{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re):
    cov N0 B (X:ℂ[X]) X=α N/b^2:=by
  unfold cov
  rw [←pow_two (X:ℂ[X]),read_second,read_first]
  field_simp [b_nonzero B]
  <;>ring
lemma cov21{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re):
    cov N0 B ((X:ℂ[X])^2) X=2*α N*(α N+1)/b^3:=by
  unfold cov
  rw [show (X:ℂ[X])^2*X=X^3 by ring,read_third,read_second,read_first]
  field_simp [b_nonzero B]
  <;>ring

theorem equal_charge{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(yL yR:ℝ):
    cov N0 B (sidePoly N 1 yL) (sidePoly N 1 yR)=α N*(yL:ℂ)*(yR:ℂ)/b^2:=by
  rw [side_one,side_one,cov_sub_left,cov_const_left,sub_zero,cov_smul_left,
    cov_sub_right,cov_const_right,sub_zero,cov_smul_right,cov11]
  ring
theorem unequal_charge{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(yL yR:ℝ):
    cov N0 B (sidePoly N 2 yL) (sidePoly N 1 yR)=
      2*α N*(α N+1)*(yL:ℂ)*(yR:ℂ)*((yL:ℂ)-b)/b^3:=by
  rw [side_two,side_one,cov_add_left,cov_const_left,add_zero,cov_sub_left]
  simp_rw [cov_smul_left,cov_sub_right,cov_const_right,sub_zero,cov_smul_right,cov21,cov11]
  field_simp [b_nonzero B]
  <;>ring
#print axioms equal_charge
#print axioms unequal_charge
end AdS5CFT4.Localization.JanusRadialCorrelation
