import AdS5CFT4.Localization.DGWRankBorel
/-! # True Borel vertical orbit and finite-color weak coefficients
The original Laplace integral B_N(t)/sqrt(t) is converted by the
monotone square chart and exact positive Gaussian rescaling. This
then gives the genuine normalized vertical series, with exact
linear and quadratic factorizations plus dominated residuals.
No unproved vanishing of the zero mode or horizontal orbit
identification has been assumed.
-/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWRankBorelDictionary
open DGWRankPolynomial DGWRankBorelBounds DGWRankBorel MassKernel
/-- Same generic monotone substitution as DGWZeroKernel.square_chart,
stated here without the SU(2)-specific imports. -/
theorem square_chart (f:ℝ→ℝ):
    (∫t in Ioi (0:ℝ),f t/sqrt t)=∫r in Ioi (0:ℝ),2*f (r^2):=by
  have h:=integral_comp_rpow_Ioi (fun t:ℝ ↦f t/sqrt t) (p:=(2:ℝ)) (by norm_num)
  rw [←h];apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
  norm_num [sqrt_sq hr.out.le,smul_eq_mul];field_simp [hr.out.ne'] <;>ring
def V(n:ℕ)(u:ℝ):ℝ:=∫t in Ioi (0:ℝ),B n t/sqrt t*exp (-u*t)
theorem square(n:ℕ)(u:ℝ):V n u=∫r in Ioi (0:ℝ),2*exp (-u*r^2)*B n (r^2):=by
  unfold V;rw [show (fun t:ℝ ↦B n t/sqrt t*exp (-u*t))=fun t ↦(B n t*exp (-u*t))/sqrt t by funext t;ring,square_chart]
  congr 1;funext r;ring
theorem scaled(n:ℕ){u:ℝ}(U:0 < u):
    sqrt u*V n u=∫r,w 0 r*B n (r^2/u) ∂mu:=by
  rw [square n u]
  let f:ℝ→ℝ:=fun r ↦2*exp (-u*r^2)*B n (r^2)
  have P:sqrt u>0:=sqrt_pos.2 U
  have E:=integral_comp_mul_left_Ioi f 0 (b:=1/sqrt u) (by positivity)
  simp only [mul_zero,one_div,inv_inv,smul_eq_mul] at E
  rw [←E]
  apply setIntegral_congr_fun measurableSet_Ioi;intro r R
  unfold f w
  dsimp
  have H:(sqrt u)^2=u:=sq_sqrt U.le
  rw [show (sqrt u)⁻¹*r=((r)/(sqrt u)) by field_simp [P.ne']]
  rw [div_pow,H,show -u*(r^2/u)= -r^2 by field_simp [U.ne']]
  simp
def actual(n:ℕ)(s:ℝ):ℝ:=(2/sqrt π)*∑'j,(∫r,w 0 r*B n (s*r^2/(p j)^2) ∂mu)/p j
def vertical(n:ℕ)(y:ℝ):ℝ:=2*sqrt y*∑'j,V n (π*y*(p j)^2)
theorem term_eq(n:ℕ){y:ℝ}(Y:0 < y)(j:ℕ):
    (∫r,w 0 r*B n ((1/(π*y))*r^2/(p j)^2) ∂mu)/p j=sqrt (π*y)*V n (π*y*(p j)^2):=by
  have P:=p_pos j
  have U:0 < π*y*(p j)^2:=by positivity
  have E:=scaled n U
  rw [sqrt_mul (by positivity : 0≤π*y),sqrt_sq P.le] at E
  have K:(fun r ↦w 0 r*B n ((1/(π*y))*r^2/(p j)^2))=fun r ↦w 0 r*B n (r^2/(π*y*(p j)^2)):=by
    funext r;congr 2;field_simp [P.ne',Y.ne',pi_ne_zero] <;>ring
  rw [K,←E];field_simp [P.ne'] <;>ring
theorem actual_vertical(n:ℕ){y:ℝ}(Y:0 < y):actual n (1/(π*y))=vertical n y:=by
  unfold actual vertical;simp_rw [term_eq n Y,tsum_mul_left,sqrt_mul pi_pos.le]
  field_simp [(sqrt_pos.2 pi_pos).ne'] <;>ring
theorem first_term {n:ℕ}(N:2 ≤ n)(j:ℕ)(s:ℝ):
    (∫r,w 0 r*B n (s*r^2/(p j)^2) ∂mu)/p j=s*(radial (q1 n) 1 j s/(p j)^3):=by
  have P:=p_pos j
  have E(r:ℝ):w 0 r*B n (s*r^2/(p j)^2)=(s/(p j)^2)*(w 1 r*q1 n (s*r^2/(p j)^2)):=by
    rw [exact_first N];unfold w;field_simp [P.ne'] <;>ring
  simp_rw [E,integral_const_mul,radial];field_simp [P.ne'] <;>ring
theorem first_exact {n:ℕ}(N:2 ≤ n)(s:ℝ):actual n s=s*series (q1 n) 1 s:=by
  unfold actual series;simp_rw [first_term N,tsum_mul_left];ring
theorem second_term {n:ℕ}(N:2 ≤ n)(j:ℕ){s:ℝ}(S:0 ≤ s):
    (∫r,w 0 r*B n (s*r^2/(p j)^2) ∂mu)/p j=
        b1 n*s*m 1/(p j)^3+s^2*radial (q2 n) 2 j s/(p j)^5:=by
  have P:=p_pos j
  have E(r:ℝ):w 0 r*B n (s*r^2/(p j)^2)=
      (b1 n*s/(p j)^2)*w 1 r+(s^2/(p j)^4)*(w 2 r*q2 n (s*r^2/(p j)^2)):=by
    rw [exact_second N (by positivity : 0 ≤ s*r^2/(p j)^2)];unfold w
    field_simp [P.ne'] <;>ring
  have I:=radial_i (q:=q2 n) (C:=M2 n) (by unfold q2;fun_prop) (fun t T ↦q2_bound N T) 2 j S
  simp_rw [E]
  rw [integral_add ((w_i 1).const_mul _) (I.const_mul _),integral_const_mul,integral_const_mul]
  change (b1 n*s/(p j)^2*m 1+s^2/(p j)^4*radial (q2 n) 2 j s)/p j=_
  field_simp [P.ne'] <;>ring
theorem second_exact {n:ℕ}(N:2 ≤ n){s:ℝ}(S:0 ≤ s):
    actual n s=b1 n*moment 3*s+s^2*series (q2 n) 2 s:=by
  have A:Summable (fun j ↦b1 n*s*m 1/(p j)^3):=by
    simpa [div_eq_mul_inv] using (sum_moment (by decide : 1 < 3)).mul_left (b1 n*s*m 1)
  have B:Summable (fun j ↦s^2*radial (q2 n) 2 j s/(p j)^5):=by
    have H:=sm (q:=q2 n) (C:=M2 n) (by unfold q2;fun_prop) (fun t T ↦q2_bound N T) (by decide : 1 ≤ 2) S
    simpa [div_eq_mul_inv,mul_assoc] using H.mul_left (s^2)
  unfold actual series
  simp_rw [second_term N _ S]
  rw [Summable.tsum_add A B]
  simp_rw [mul_div_assoc,tsum_mul_left]
  have K:(∑'j,m 1/(p j)^3)=m 1*moment 3:=by unfold moment;rw [←tsum_mul_left];congr 1;funext j;ring
  rw [K]
  norm_num only
  rw [m1]
  field_simp [(sqrt_pos.2 pi_pos).ne'] <;>ring
theorem linear {n:ℕ}(N:2 ≤ n):
    Tendsto (fun s ↦actual n s/((n:ℝ)*s)) (𝓝[>] (0:ℝ))
      (𝓝 ((3/2)*((n:ℝ)^2-1)*moment 3)):=by
  have P:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have H: b1 n*moment 3/(n:ℝ)=(3/2)*((n:ℝ)^2-1)*moment 3:=by unfold b1;field_simp [P] <;>ring
  rw [←H]
  apply ((first N).div_const (n:ℝ)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  rw [first_exact N];field_simp [P,S.out.ne'] <;>ring
theorem quadratic {n:ℕ}(N:2 ≤ n):
    Tendsto (fun s ↦(actual n s-b1 n*moment 3*s)/((n:ℝ)*s)^2) (𝓝[>] (0:ℝ))
      (𝓝 (-(75/8)*((n:ℝ)^2-1)*moment 5)):=by
  have P:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have H: (3/2)*b2 n*moment 5/(n:ℝ)^2= -(75/8)*((n:ℝ)^2-1)*moment 5:=by unfold b2;field_simp [P] <;>ring
  rw [←H]
  apply ((second N).div_const ((n:ℝ)^2)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  rw [second_exact N S.out.le];field_simp [P,S.out.ne'] <;>ring
#print axioms actual_vertical
#print axioms linear
#print axioms quadratic
end AdS5CFT4.Localization.DGWRankBorelDictionary
