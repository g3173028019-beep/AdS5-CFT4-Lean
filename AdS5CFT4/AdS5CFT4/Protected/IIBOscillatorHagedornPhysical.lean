import AdS5CFT4.Protected.IIBOscillatorHagedornLimit
noncomputable section
namespace AdS5CFT4.Protected.IIBOscillatorHagedorn
open Real Filter Set
open scoped Topology

def A:ℝ:=2*π^2
lemma Apos:0<A:=by unfold A;positivity
structure ChiralCount where
 a : ℕ→ℝ
 nonneg : ∀ n,0≤a n
 trace : ∀ t:ℝ,0<t→HasSum (fun n:ℕ=>a n*exp (-t*(n:ℝ))) (exp (logZ t))
def closed(C:ChiralCount)(b:ℝ)(n:ℕ):ℝ:=C.a n^2*exp (-b*sqrt (n:ℝ))
lemma closed_nonneg(C:ChiralCount)(b:ℝ)(n:ℕ):0≤closed C b n:=by unfold closed;positivity
lemma coeff_upper(C:ChiralCount)(t:ℝ)(ht:0<t)(n:ℕ):C.a n≤exp (logZ t+t*(n:ℝ)):=by
 have H: C.a n*exp (-t*(n:ℝ))≤exp (logZ t):=by
  rw [←(C.trace t ht).tsum_eq];exact (C.trace t ht).summable.le_tsum n (fun i _=>mul_nonneg (C.nonneg i) (exp_pos _).le)
 have E:=mul_le_mul_of_nonneg_right H (exp_pos (t*(n:ℝ))).le
 calc C.a n=C.a n*exp (-t*(n:ℝ))*exp (t*(n:ℝ)):=by rw [mul_assoc,←exp_add];simp
      _≤_:=E
      _=_:=by rw [←exp_add]
lemma root_exp_summable(c:ℝ)(hc:0<c):Summable (fun n:ℕ=>exp (-c*sqrt (n:ℝ))):=by
 have B:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by simpa using ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable
 apply (summable_nat_add_iff 1).1
 apply Summable.of_nonneg_of_le (fun _=>(exp_pos _).le) _ (B.mul_left (24/c^4))
 intro n
 have E:0<(n:ℝ)+1:=by positivity
 have H:=Real.pow_div_factorial_le_exp (c*sqrt ((n:ℝ)+1)) (mul_nonneg hc.le (sqrt_nonneg ((n:ℝ)+1))) 4
 norm_num at H
 have K:(c*sqrt ((n:ℝ)+1))^4=c^4*((n:ℝ)+1)^2:=by rw [mul_pow,show (sqrt ((n:ℝ)+1))^4=((sqrt ((n:ℝ)+1))^2)^2 by ring,sq_sqrt E.le]
 rw [K] at H
 push_cast
 rw [show -c*sqrt ((n:ℝ)+1)= -(c*sqrt ((n:ℝ)+1)) by ring,exp_neg,←one_div]
 have J: (24/c^4)*(1/((n:ℝ)+1)^2)=24/(c^4*((n:ℝ)+1)^2):=by field_simp [hc.ne',E.ne'] <;> ring
 rw [J]
 apply (div_le_div_iff₀ (exp_pos _) (by positivity)).2
 linarith

lemma actual_eventual_upper(C:ChiralCount)(r:ℝ)(hr:sqrt A<r):
 ∀ᶠn:ℕ in atTop,C.a n≤exp (2*r*sqrt (n:ℝ)):=by
 have R:0<r:=(sqrt_pos.2 Apos).trans hr
 have H:A<r^2:=by
  have E:=mul_self_lt_mul_self (sqrt_nonneg A) hr
  rw [←sq_sqrt Apos.le]
  nlinarith
 let t:=fun n:ℕ=>r/sqrt (n:ℝ)
 have T0:Tendsto t atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
 have T:Tendsto t atTop (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.2;refine ⟨T0,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn;change 0<t n;unfold t;positivity
 have F:∀ᶠn:ℕ in atTop,t n*logZ (t n)<r^2:=(actual_high_temperature.comp T).eventually_lt_const (by simpa [A] using H)
 filter_upwards [F,eventually_gt_atTop (0:ℕ)] with n E hn
 have S:0<sqrt (n:ℝ):=sqrt_pos.2 (by exact_mod_cast hn)
 have P:0<t n:=div_pos R S
 have K:t n*(r*sqrt (n:ℝ))=r^2:=by unfold t;field_simp [S.ne'] <;>ring
 have L:logZ (t n)≤r*sqrt (n:ℝ):=(mul_le_mul_iff_left₀ P).1 (by simpa only [mul_comm] using (E.le.trans_eq K.symm))
 have J:t n*(n:ℝ)=r*sqrt (n:ℝ):=by
  unfold t;field_simp [S.ne'];nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
 apply (coeff_upper C (t n) P n).trans
 apply exp_le_exp.2;rw [J];linarith

theorem closed_converges(C:ChiralCount)(b:ℝ)(hb:4*sqrt A<b):Summable (closed C b):=by
 let r:ℝ:=(sqrt A+b/4)/2
 have R:sqrt A<r:=by dsimp [r];linarith
 have D:0<b-4*r:=by dsimp [r];linarith
 have H:∀ᶠn:ℕ in atTop,closed C b n≤exp (-(b-4*r)*sqrt (n:ℝ)):=by
  filter_upwards [actual_eventual_upper C r R] with n E
  unfold closed
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (C.nonneg n) E 2) (exp_pos _).le).trans_eq
  rw [←exp_nat_mul,←exp_add];congr 1;push_cast;ring
 obtain ⟨m,Hm⟩:=eventually_atTop.1 H
 apply (summable_nat_add_iff m).1
 exact Summable.of_nonneg_of_le (fun n=>closed_nonneg C b (n+m)) (fun n=>Hm (n+m) (by omega)) ((summable_nat_add_iff m).2 (root_exp_summable _ D))

#print axioms actual_eventual_upper
#print axioms closed_converges
end AdS5CFT4.Protected.IIBOscillatorHagedorn
