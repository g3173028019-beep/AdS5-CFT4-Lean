import AdS5CFT4.Protected.StressTensorWardFactor
/-! # Stress-multiplet tree Ward difference operator in the external Mellin convention
A multiplication by U^i V^j shifts the positive real Mellin variables by
+i,+j wherever the shifted integrals exist. The reduced Gamma measure has
Γ(k+2), not Γ(k), k=2−s−t. This file identifies the six shift coefficients;
it does not authorize contour shifts across physical exchange poles. -/
noncomputable section
namespace AdS5CFT4.Protected.MultipletWard
open Real MeasureTheory Set Filter
def six {K:Type*} [CommRing K] (S T:K) (a b c d e f:K):=
  T*a+(1-S-T)*b+S*c+(T^2-S*T-T)*d+(S^2-S*T-S)*e+S*T*f
theorem spacetime_pref {K:Type*} [Field K] (U V S T:K):
    Ward2222.invariantPref U V S T=six S T 1 V (V^2) U (U*V) (U^2):=by
  unfold Ward2222.invariantPref six;ring
def rise {K:Type*} [Semiring K] (p:K):ℕ→K | 0=>1 | n+1=>rise p n*(p+n)
def shift {K:Type*} [Field K] (R:K→K→K) (s t:K) (i j:ℕ):=
  let k:=2-s-t
  (rise s i*rise t j*rise k (2-i-j))^2*R (s+i) (t+j)
def op {K:Type*} [Field K] (R:K→K→K) (s t S T:K):=
  six S T (shift R s t 0 0) (shift R s t 0 1) (shift R s t 0 2)
    (shift R s t 1 0) (shift R s t 1 1) (shift R s t 2 0)
theorem gamma_rise (p:ℝ) (hp:0<p) (i:ℕ):Gamma (p+i)=rise p i*Gamma p:=by
  induction i with
  |zero=>simp [rise]
  |succ n H=>
    rw [Nat.cast_succ,←add_assoc,Gamma_add_one (by positivity),H,rise];ring
theorem shifted_measure {s t:ℝ} (hs:0<s) (ht:0<t) (hk:0<2-s-t) {i j:ℕ} (h:i+j≤2):
    Gamma (s+i)^2*Gamma (t+j)^2*Gamma (2-(s+i)-(t+j)+2)^2=
    (rise s i*rise t j*rise (2-s-t) (2-i-j))^2*(Gamma s^2*Gamma t^2*Gamma (2-s-t)^2):=by
  have e:2-(s+i)-(t+j)+2=(2-s-t)+(↑(2-i-j :ℕ):ℝ):=by
    rw [Nat.cast_sub (by omega : j≤2-i),Nat.cast_sub (by omega : i≤2)];norm_num;ring
  rw [e,gamma_rise s hs,gamma_rise t ht,gamma_rise _ hk];ring
/-- Common prefactor 4/dim(g) is external to this conventional rational seed;
it gives (8/c) times 1/[(s_phys−2)(t_phys−2)(u_tilde−2)] for c=dim(g)/4. -/
def seed {K:Type*} [Field K] (s t:K):=1/((1-s)*(1-t)*(s+t-3))
def rationalWard {K:Type*} [Field K] (s t S T:K):=4*op seed s t S T
def simplified {K:Type*} [Field K] (s t k S T:K):=4*six S T
  (-(k^2*(k+1))/((1-s)*(1-t))) (t*k/(1-s)) (-(t^2*(t+1))/((1-s)*(1-k)))
  (s*k/(1-t)) (s*t/(1-k)) (-(s^2*(s+1))/((1-t)*(1-k)))
theorem reduce {K:Type*} [Field K] [CharZero K] (s t k S T:K) (st:s+t+k=2)
    (hs:s≠0) (ht:t≠0) (hk:k≠0) (hs1:s+1≠0) (ht1:t+1≠0) (hk1:k+1≠0) :
    rationalWard s t S T=simplified s t k S T:=by
  have K0:2-s-t=k:=by linear_combination -st
  have d0:s+t-3= -(k+1):=by linear_combination st
  have d1:s+t+1-3= -k:=by linear_combination st
  have d2:s+t+2-3=1-k:=by linear_combination st
  unfold rationalWard op shift seed simplified;simp only [K0,rise,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Nat.reduceSub,add_zero,one_mul,mul_one]
  have x1:1-(s+1)= -s:=by ring
  have x2:1-(s+2)= -(s+1):=by ring
  have y1:1-(t+1)= -t:=by ring
  have y2:1-(t+2)= -(t+1):=by ring
  have D10:s+1+t-3= -k:=by linear_combination st
  have D01:s+(t+1)-3= -k:=by linear_combination st
  have D20:s+2+t-3=1-k:=by linear_combination st
  have D11:s+1+(t+1)-3=1-k:=by linear_combination st
  have D02:s+(t+2)-3=1-k:=by linear_combination st
  simp only [x1,x2,y1,y2,d0,D10,D01,D20,D11,D02]
  congr 1
  congr 1
  all_goals
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
    field_simp [hs,ht,hk,hs1,ht1,hk1] <;> ring
end AdS5CFT4.Protected.MultipletWard
#print axioms AdS5CFT4.Protected.MultipletWard.shifted_measure
#print axioms AdS5CFT4.Protected.MultipletWard.reduce
