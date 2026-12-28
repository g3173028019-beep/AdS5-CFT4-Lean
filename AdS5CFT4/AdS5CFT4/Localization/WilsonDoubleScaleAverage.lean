import AdS5CFT4.Localization.WilsonDoubleScaleError
import AdS5CFT4.Localization.WilsonDoubleScaleMoments
/-! The true positive Bessel occupation measure controls the
complete tilted Laguerre correction, including the tails and all
finite ranks in the critical window. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.WilsonDoubleScale
def average(n:ℕ)(a:ℝ):ℝ:=(∑'k,w (tilted n a) k*resid n a k)/Z (tilted n a)
theorem resid_sum {n:ℕ}(N:0<n)(a:ℝ):Summable (fun k↦w (tilted n a) k*resid n a k):=by
  apply (w_summable (tilted n a)).of_nonneg_of_le (fun k↦mul_nonneg (w_nonneg _ _) (resid_nonneg N a k))
  intro k;simpa using mul_le_mul_of_nonneg_left (resid_bound N a k) (w_nonneg (tilted n a) k)
theorem general_spread (a b:ℝ):
    Summable (fun k:ℕ↦((k:ℝ)-a)^2*w b k):=by
  apply (((second_sum b).sub ((first_sum b).mul_left (2*a))).add ((w_summable b).mul_left (a^2))).congr
  intro k;ring
theorem general_bound (a b:ℝ)(B:0≤b):
    (∑'k:ℕ,((k:ℝ)-a)^2*w b k)≤(8*b+2*(b-a)^2)*Z b:=by
  have H(k:ℕ):((k:ℝ)-a)^2*w b k≤
      2*(((k:ℝ)-b)^2*w b k)+2*(b-a)^2*w b k:=by
    have F:((k:ℝ)-a)^2≤2*((k:ℝ)-b)^2+2*(b-a)^2:=by
      nlinarith only [sq_nonneg ((k:ℝ)-b-(b-a))]
    calc
      _≤_:=mul_le_mul_of_nonneg_right F (w_nonneg b k)
      _=_:=by ring
  have E:= (general_spread a b).tsum_le_tsum H
    (((spread_sum b).mul_left 2).add ((w_summable b).mul_left (2*(b-a)^2)))
  rw [((spread_sum b).mul_left 2).tsum_add ((w_summable b).mul_left _),tsum_mul_left,tsum_mul_left,
    ←spread,←z_eq] at E
  nlinarith only [E,spread_bound B]
theorem average_bound {n:ℕ}(N:0<n){a:ℝ}(A:0≤a)(U:radius n a≤(n:ℝ)/2):
    |average n a-target n a|≤error n a+(8*tilted n a+2*(tilted n a-a)^2)/n:=by
  let b:=tilted n a
  have B:0≤b:=by unfold b tilted;positivity
  have P:0<(n:ℝ):=by positivity
  have Z0:=z_pos b
  have G(k:ℕ):|w b k*resid n a k-w b k*target n a|≤
      error n a*w b k+((k:ℝ)-a)^2*w b k/n:=by
    rw [←mul_sub,abs_mul,abs_of_nonneg (w_nonneg b k)]
    calc
      _≤w b k*(error n a+((k:ℝ)-a)^2/n):=
        mul_le_mul_of_nonneg_left (point_error N A U k) (w_nonneg b k)
      _=_:=by ring
  have S:Summable (fun k:ℕ↦w b k*resid n a k-w b k*target n a):=
    (resid_sum N a).sub ((w_summable b).mul_right _)
  have D:=(((w_summable b).mul_left (error n a)).add ((general_spread a b).div_const n))
  have I:=S.abs.tsum_le_tsum G D
  rw [((w_summable b).mul_left _).tsum_add ((general_spread a b).div_const _),
    tsum_mul_left,tsum_div_const,←z_eq] at I
  have J:|(∑'k,w b k*resid n a k)-target n a*Z b|≤
      error n a*Z b+(∑'k:ℕ,((k:ℝ)-a)^2*w b k)/n:=by
    apply le_trans _ I
    have H:=norm_tsum_le_tsum_norm (f:=fun k:ℕ↦w b k*resid n a k-w b k*target n a) S.norm
    simp only [Real.norm_eq_abs] at H
    rw [(resid_sum N a).tsum_sub ((w_summable b).mul_right _),tsum_mul_right,←z_eq,mul_comm (Z b)] at H
    exact H
  unfold average
  change |(∑'k,w b k*resid n a k)/Z b-target n a|≤error n a+(8*b+2*(b-a)^2)/n
  have E: (∑'k,w b k*resid n a k)/Z b-target n a=
      ((∑'k,w b k*resid n a k)-target n a*Z b)/Z b:=by field_simp
  rw [E,abs_div,abs_of_pos Z0]
  apply (div_le_div_of_nonneg_right J Z0.le).trans
  apply (div_le_div_of_nonneg_right (add_le_add le_rfl
    (div_le_div_of_nonneg_right (general_bound a b B) P.le)) Z0.le).trans
  rw [show (error n a*Z b+(8*b+2*(b-a)^2)*Z b/n)/Z b=
    error n a+(8*b+2*(b-a)^2)/n by field_simp]
#print axioms average_bound
end AdS5CFT4.Localization.WilsonDoubleScale
