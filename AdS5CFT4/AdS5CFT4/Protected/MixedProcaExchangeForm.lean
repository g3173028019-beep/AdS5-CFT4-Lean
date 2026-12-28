import AdS5CFT4.Protected.VectorExchangeMaxwell
/-! Generic mixed current of external charges 2,p (p=n+2) in
AdS₅. Work in the actual orthonormal Poincaré frame and differentiate
every component of its one-form. The reduced Proca mass p(p−2)
is fixed independently by the S⁵ KK spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Mixed
open Real Filter
open scoped Topology
def weight(n:ℕ)(a b:P)(x:P):ℝ:=K x a*(K x b)^(n+1)
def logarithmic(n:ℕ)(a b:P)(x:P)(i:I):ℝ:=v x a i+((n:ℝ)+1)*v x b i
def diffV(a b:P)(x:P)(j:I):ℝ:=v x a j-v x b j
def biv(a b:P)(x:P)(i j:I):ℝ:=v x a i*v x b j-v x b i*v x a j
def potential(n:ℕ)(a b:P)(x:P)(j:I):ℝ:=weight n a b x*diffV a b x j/(2*((n:ℝ)+2)*Q a b)
def strength(n:ℕ)(a b:P)(x:P)(i j:I):ℝ:=-(weight n a b x*biv a b x i j)/(2*Q a b)
def current(n:ℕ)(a b:P)(x:P)(j:I):ℝ:=(K x b)^(n+2)*fgrad (fun w=>K w a^2) x j-
 (K x a)^2*fgrad (fun w=>K w b^(n+2)) x j
lemma K_positive{x a:P}(hz:0<x 0)(ha:a 0=0):0<K x a:=div_pos hz (qpos hz ha)
lemma bb_deriv(n:ℕ){x b:P}(hz:0<x 0)(hb:b 0=0)(i:I):
 HasDerivAt (fun t=>K (seg x i t) b^(n+1))
 (((n:ℝ)+1)*(K x b)^(n+1)*v x b i/x 0) 0:=by
 have H:=(kD hz hb i).fun_pow (n+1)
 convert H using 1
 simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,seg0,pow_succ];ring
lemma weight_deriv(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(i:I):
 HasDerivAt (fun t=>weight n a b (seg x i t))
 (weight n a b x*logarithmic n a b x i/x 0) 0:=by
 have H:=(kD hz ha i).mul (bb_deriv n hz hb i)
 convert H using 1
 · funext t;rfl
 · simp only [weight,logarithmic,seg0,Nat.cast_add,Nat.cast_one];ring
lemma fgrad_weight(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(i:I):
 fgrad (weight n a b) x i=weight n a b x*logarithmic n a b x i:=by
 unfold fgrad dir;rw [(weight_deriv n hz ha hb i).deriv];field_simp [hz.ne']
lemma current_read(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(j:I):
 current n a b x j=(K x a)^2*(K x b)^(n+2)*(2*v x a j-((n:ℝ)+2)*v x b j):=by
 unfold current fgrad dir
 rw [((kD hz ha j).fun_pow 2).deriv,((kD hz hb j).fun_pow (n+2)).deriv]
 simp only [seg0,Nat.cast_add,Nat.cast_ofNat,show n+2-1=n+1 by omega,show 2-1=1 by omega,pow_one]
 rw [pow_succ (K x b) (n+1)]
 field_simp [hz.ne'] <;>ring
lemma diff_covar{x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 dcov (diffV a b) x i j=v x a i*v x a j-v x b i*v x b j:=by
 have Ea:=busemann_hess hz ha i j
 have Eb:=busemann_hess hz hb i j
 simp only [dcov,dir,diffV] at Ea Eb ⊢
 have VD:=((vD hz ha i j).sub (vD hz hb i j)).deriv
 change deriv (fun s=>v (seg x i s) a j-v (seg x i s) b j) 0=_ at VD
 rw [VD]
 rw [(vD hz ha i j).deriv] at Ea
 rw [(vD hz hb i j).deriv] at Eb
 linarith
lemma actual_cov_potential(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hQ:Q a b≠0)(i j:I):
 dcov (potential n a b) x i j=
 weight n a b x/(2*((n:ℝ)+2)*Q a b)*
 (logarithmic n a b x i*diffV a b x j+v x a i*v x a j-v x b i*v x b j):=by
 have W:=weight_deriv n hz ha hb i
 have V:=(vD hz ha i j).sub (vD hz hb i j)
 have D:=((W.mul V).div_const (2*((n:ℝ)+2)*Q a b)).deriv
 simp only [dcov,dir,potential,diffV,Pi.mul_apply,Pi.sub_apply] at D ⊢
 rw [D];simp only [seg0]
 have E:=diff_covar hz ha hb i j
 simp only [dcov,dir,diffV] at E
 have VD:=V.deriv
 change deriv (fun s=>v (seg x i s) a j-v (seg x i s) b j) 0=_ at VD
 rw [VD] at E
 have hp:((n:ℝ)+2)≠0:=by positivity
 field_simp [hz.ne',hQ,hp] at E ⊢
 linear_combination weight n a b x*E
/-- Full exterior derivative of the explicit solution in the original
five-coordinate frame, including the Levi-Civita terms. -/
theorem actual_curl(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hQ:Q a b≠0)(i j:I):
 exterior (potential n a b) x i j=strength n a b x i j:=by
 rw [exterior,actual_cov_potential n hz ha hb hQ i j,actual_cov_potential n hz ha hb hQ j i]
 simp only [diffV,logarithmic,strength,biv]
 push_cast
 have hp:((n:ℝ)+2)≠0:=by positivity
 field_simp [hQ,hp] <;>ring
end AdS5CFT4.Protected.Witten.VectorExchange.Mixed
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.actual_curl
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.current_read
