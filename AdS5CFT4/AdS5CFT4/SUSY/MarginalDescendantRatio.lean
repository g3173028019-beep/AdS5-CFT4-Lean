import AdS5CFT4.SUSY.MarginalDescendantSource
/-! Exact ratio of the measured scalar descendant spectral
weights. We compare true inverse energy-gap moments to
w_n/(n+1)^p, whose ratio has a regular first derivative at 1/n=0.
No Stirling asymptotic theorem or unknown spectral weight assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real

def scaledWeight(Δa Δb:ℝ)(p n:ℕ):ℝ:=
 spectralWeight Δa Δb n/((n:ℝ)+1)^p
def ratioFun(Δa Δb:ℝ)(p:ℕ)(x:ℝ):ℝ:=
 (1+(threeHalfA Δa Δb-1)*x)^2*(1+(threeHalfA Δa Δb-2)*x)^2/
 ((1+x)^(p+1)*(1+(Δb-1)*x)*(1+(Δb-2)*x))

lemma scaledWeight_nonneg(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(p n:ℕ):
 0≤scaledWeight Δa Δb p n:=by
 unfold scaledWeight spectralWeight
 positivity [descDen_pos hΔ n]
lemma descDen_succ(Δ:ℝ)(n:ℕ):
 descDen Δ (n+1)=descDen Δ n*((n:ℝ)+1)*((n:ℝ)+2)*(Δ+n)*(Δ-1+n):=by
 unfold descDen
 rw [Nat.factorial_succ (n+1),Nat.factorial_succ n,rise_succ,rise_succ]
 push_cast
 ring
lemma ratio_atom(m k:ℝ)(hm:m≠0):1+k*m⁻¹=(m+k)/m:=by field_simp
lemma actual_ratio_fractions(m g c d a b:ℝ)(p:ℕ)
    (hm:m≠0)(hg:g≠0)(hc:c≠0)(hd:d≠0):
 (a/m)^2*(b/m)^2/((g/m)^(p+1)*(c/m)*(d/m))=
 a^2*b^2/(m*g*c*d)*(m^p/g^p):=by
 rw [div_pow,div_pow,div_pow,pow_succ m p,pow_succ g p,pow_two m]
 field_simp [hm,hg,hc,hd] <;>ring
lemma ratio_read(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(p n:ℕ):
 ratioFun Δa Δb p (((n:ℝ)+1)⁻¹)=
 (threeHalfA Δa Δb+n)^2*(threeHalfA Δa Δb-1+n)^2/
 (((n:ℝ)+1)*((n:ℝ)+2)*(Δb+n)*(Δb-1+n))*
 (((n:ℝ)+1)^p/((n:ℝ)+2)^p):=by
 have A:0<(n:ℝ)+1:=by positivity
 have B:0<(n:ℝ)+2:=by positivity
 have C:0<Δb+n:=by positivity
 have D:0<Δb-1+n:=by positivity
 unfold ratioFun
 rw [ratio_atom _ _ A.ne',ratio_atom _ _ A.ne',ratio_atom _ _ A.ne',
     ratio_atom _ _ A.ne']
 rw [show 1+(((n:ℝ)+1)⁻¹)=((n:ℝ)+2)/((n:ℝ)+1) by field_simp [A.ne'];ring]
 rw [show (n:ℝ)+1+(threeHalfA Δa Δb-1)=threeHalfA Δa Δb+n by ring,
     show (n:ℝ)+1+(threeHalfA Δa Δb-2)=threeHalfA Δa Δb-1+n by ring,
     show (n:ℝ)+1+(Δb-1)=Δb+n by ring,
     show (n:ℝ)+1+(Δb-2)=Δb-1+n by ring]
 exact actual_ratio_fractions _ _ _ _ _ _ p A.ne' B.ne' C.ne' D.ne'
theorem actual_scaledWeight_step(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(p n:ℕ):
 scaledWeight Δa Δb p (n+1)=ratioFun Δa Δb p (((n:ℝ)+1)⁻¹)*scaledWeight Δa Δb p n:=by
 have A:0<(n:ℝ)+1:=by positivity
 have B:0<(n:ℝ)+2:=by positivity
 have C:0<Δb+n:=by positivity
 have D:0<Δb-1+n:=by positivity
 rw [ratio_read Δa hΔ p n]
 unfold scaledWeight spectralWeight
 rw [descDen_succ,rise_succ,rise_succ]
 push_cast
 rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
 field_simp [A.ne',B.ne',C.ne',D.ne',(descDen_pos hΔ n).ne'] <;>ring
lemma ratioFun_at_zero(Δa Δb:ℝ)(p:ℕ):ratioFun Δa Δb p 0=1:=by simp [ratioFun]
lemma affine_zero_deriv(k:ℝ):HasDerivAt (fun x:ℝ=>1+k*x) k 0:=by
 simpa using ((hasDerivAt_id' (0:ℝ)).const_mul k).const_add 1
theorem actual_ratio_derivative(Δa Δb:ℝ)(p:ℕ):
 HasDerivAt (ratioFun Δa Δb p) (4-2*Δa-p) 0:=by
 let u:=threeHalfA Δa Δb
 have N:=((affine_zero_deriv (u-1)).pow 2).mul ((affine_zero_deriv (u-2)).pow 2)
 have D:=(((affine_zero_deriv 1).pow (p+1)).mul (affine_zero_deriv (Δb-1))).mul (affine_zero_deriv (Δb-2))
 have H:=N.fun_div D (by norm_num)
 convert H using 1
 · funext x
   simp [ratioFun,u]
 · simp [u,threeHalfA]
   ring

#print axioms actual_scaledWeight_step
#print axioms actual_ratio_derivative
end AdS5CFT4.SUSY.MarginalDescendant
