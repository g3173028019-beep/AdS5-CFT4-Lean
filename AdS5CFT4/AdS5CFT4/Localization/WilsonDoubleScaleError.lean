import AdS5CFT4.Localization.WilsonDoubleScaleTilt
/-! Uniform pointwise estimate on the entire original finite
Laguerre sum after tilting. A tail outside the saddle window is
controlled by the squared occupation deviation, not dropped. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.WilsonDoubleScale
def radius(n:ℕ)(a:ℝ):ℝ:=a+sqrt n
def error(n:ℕ)(a:ℝ):ℝ:=
  let u:=radius n a
  u/(2*n)+sqrt n*u^2/(2*(n:ℝ)^2)+u^2/(4*(n:ℝ)^2)+u/(12*(n:ℝ)^2)+
    2*(u+1)*(u/n)^3
def target(n:ℕ)(a:ℝ):ℝ:=exp (-a^3/(6*(n:ℝ)^2))
theorem error_nonneg {n:ℕ}{a:ℝ}(A:0≤a):0≤error n a:=by unfold error radius;dsimp;positivity
theorem exp_one_lip {x y:ℝ}(X:x≤0)(Y:y≤0):|exp x-exp y|≤|x-y|:=by
  have D(a b:ℝ)(H:a≤b)(B:b≤0):exp b-exp a≤b-a:=by
    have E:exp b*(1-exp (a-b))=exp b-exp a:=by
      rw [mul_sub,mul_one,←exp_add];congr 2;ring
    have F:1-exp (a-b)≤b-a:=by linarith [Real.add_one_le_exp (a-b)]
    calc
      _=exp b*(1-exp (a-b)):=E.symm
      _≤exp b*(b-a):=mul_le_mul_of_nonneg_left F (exp_pos _).le
      _≤1*(b-a):=mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr B) (sub_nonneg.mpr H)
      _=_:=one_mul _
  rcases le_total x y with H|H
  · rw [abs_sub_comm (exp x),abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr H)),
      abs_of_nonneg (sub_nonneg.mpr H)];exact D x y H Y
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr H)),abs_of_nonneg (sub_nonneg.mpr H)]
    exact D y x H X
theorem cubic_error {n k:ℕ}{a u:ℝ}(A:0≤a)(AU:a≤u)(KU:(k:ℝ)≤u)(W:|(k:ℝ)-a|≤sqrt n):
    |cubic n k-a^3/(6*(n:ℝ)^2)|≤sqrt n*u^2/(2*(n:ℝ)^2)+u^2/(4*(n:ℝ)^2)+u/(12*(n:ℝ)^2):=by
  have E:cubic n k-a^3/(6*(n:ℝ)^2)=
      ((k:ℝ)-a)*((k:ℝ)^2+k*a+a^2)/(6*(n:ℝ)^2)+(k:ℝ)^2/(4*(n:ℝ)^2)+(k:ℝ)/(12*(n:ℝ)^2):=by
    unfold cubic;ring
  have U:0≤u:=A.trans AU
  have K:0≤(k:ℝ):=by positivity
  rw [E]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_div,abs_mul,abs_of_nonneg (show 0≤(k:ℝ)^2+k*a+a^2 by positivity),
        abs_of_nonneg (show 0≤6*(n:ℝ)^2 by positivity)]
      have S:(k:ℝ)^2+k*a+a^2≤3*u^2:=by
        have P: (k:ℝ)^2≤u^2:=pow_le_pow_left₀ K KU 2
        have Q: a^2≤u^2:=pow_le_pow_left₀ A AU 2
        have R: (k:ℝ)*a≤u*u:=mul_le_mul KU AU A U
        nlinarith only [P,Q,R]
      calc
        _≤sqrt n*(3*u^2)/(6*(n:ℝ)^2):=div_le_div_of_nonneg_right
          (mul_le_mul W S (by positivity) (by positivity)) (by positivity)
        _=_:=by ring
    · rw [abs_of_nonneg (by positivity)]
      gcongr
  · rw [abs_of_nonneg (by positivity)]
    gcongr
theorem point_error {n:ℕ}(N:0<n){a:ℝ}(A:0≤a)(U:radius n a≤(n:ℝ)/2)(k:ℕ):
    |resid n a k-target n a|≤error n a+((k:ℝ)-a)^2/n:=by
  have P:0<(n:ℝ):=by positivity
  have T0:0<target n a:=exp_pos _
  have T1:target n a≤1:=by
    unfold target;apply exp_le_one_iff.mpr
    rw [neg_div];exact neg_nonpos.mpr (by positivity)
  have R0:=resid_nonneg N a k
  have R1:=resid_bound N a k
  by_cases W:|(k:ℝ)-a|≤sqrt n
  · let u:=radius n a
    have U0:0≤u:=by unfold u radius;positivity
    have AU:a≤u:=by unfold u radius;linarith [sqrt_nonneg (n:ℝ)]
    have KU:(k:ℝ)≤u:=by have X:=(abs_le.mp W).2;unfold u radius;linarith
    have KH:(k:ℝ)/n≤1/2:=(div_le_iff₀ P).mpr (by linarith)
    have K:k<n:=by
      have H:(k:ℝ)<(n:ℝ):=by linarith
      exact_mod_cast H
    have C:=corr_pos N K
    have RV:resid n a k=exp ((a*k-a^2/2)/n+log (correction n k)):=by
      rw [resid,exp_add,exp_log C]
    have Hlog:(a*k-a^2/2)/n+log (correction n k)≤0:=by
      apply exp_le_one_iff.mp;rw [←RV];exact R1
    have Tlog:-a^3/(6*(n:ℝ)^2)≤0:=by
      rw [neg_div];exact neg_nonpos.mpr (by positivity)
    have B:=exp_one_lip Hlog Tlog
    have LE:=log_error N K KH
    have CE:=cubic_error A AU KU W
    have Q:=exponent_identity n k a
    have X:(a*k-a^2/2)/n+log (correction n k)-(-a^3/(6*(n:ℝ)^2))=
      (-((k:ℝ)-a)^2/(2*n)-(k:ℝ)/(2*n))+
      (log (correction n k)+quadratic n k+cubic n k)-
      (cubic n k-a^3/(6*(n:ℝ)^2)):=by rw [←Q];ring
    rw [←RV] at B
    apply B.trans
    rw [X]
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    have D:-((k:ℝ)-a)^2/(2*n)-(k:ℝ)/(2*n)≤0:=by
      have D1:0≤((k:ℝ)-a)^2/(2*n):=by positivity
      have D2:0≤(k:ℝ)/(2*n):=by positivity
      rw [neg_div];linarith
    rw [abs_of_nonpos D]
    have G:2*((k:ℝ)+1)*((k:ℝ)/n)^3≤2*(u+1)*(u/n)^3:=by gcongr
    have F:(k:ℝ)/(2*n)≤u/(2*n):=div_le_div_of_nonneg_right KU (by positivity)
    have H:0≤((k:ℝ)-a)^2/n:=by positivity
    unfold error
    dsimp only
    change -(-((k:ℝ)-a)^2/(2*n)-(k:ℝ)/(2*n))+
      |log (correction n k)+quadratic n k+cubic n k|+
      |cubic n k-a^3/(6*(n:ℝ)^2)|≤_
    have J:((k:ℝ)-a)^2/(2*n)=((k:ℝ)-a)^2/n/2:=by ring
    rw [neg_div,neg_sub,J]
    dsimp [u] at G F CE
    linarith
  · have H:sqrt (n:ℝ) < |(k:ℝ)-a|:=lt_of_not_ge W
    have Q:1≤((k:ℝ)-a)^2/n:=by
      apply (le_div_iff₀ P).mpr
      have D:=pow_le_pow_left₀ (sqrt_nonneg (n:ℝ)) H.le 2
      rw [sq_sqrt P.le,sq_abs] at D
      simpa using D
    have R:|resid n a k-target n a|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
    linarith [error_nonneg (n:=n) A]
#print axioms point_error
end AdS5CFT4.Localization.WilsonDoubleScale
