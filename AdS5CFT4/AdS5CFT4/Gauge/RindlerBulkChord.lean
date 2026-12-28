import AdS5CFT4.Gauge.RindlerStripKMS
/-! The genuine ambient two-point invariant of the identified AdS5
boost wedge. Its two branch points ±1 are avoided throughout the
open KMS strip, because the two independent radial coefficients are
bounded by the actual positive hyperbolic geometry. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Set Complex
def hPair(X Y:HAmbient):ℝ:= -(X 0*Y 1+X 1*Y 0)/2+X 2*Y 2+X 3*Y 3
def boostPair(X Y:BAmbient):ℝ:= -X 0*Y 0+X 1*Y 1
def bulkZ(L r R h:ℝ)(z:ℂ):ℂ:=
  ((r*R*h:ℝ):ℂ)/(L:ℂ)^2-((boostRadius L r*boostRadius L R:ℝ):ℂ)/(L:ℂ)^2*Complex.cosh z
theorem h_pair_exact(r R s y z S Y Z:ℝ):
    hPair (hEmbed r s y z) (hEmbed R S Y Z)= -r*R*hInvariant s y z S Y Z:=by
  simp [hPair,hEmbed,hInvariant,rho,Real.exp_neg]
  field_simp [(exp_pos s).ne',(exp_pos S).ne']
  ring
theorem boost_pair_exact(R S t T:ℝ):boostPair (boostEmbed R t) (boostEmbed S T)=R*S*Real.cosh (t-T):=by
  simp [boostPair,boostEmbed,Real.cosh_sub]
  ring
theorem true_bulk_invariant {L r R:ℝ}(lp:0<L)(s y z t S Y Z T:ℝ):
    bulkZ L r R (hInvariant s y z S Y Z) (((t-T)/L:ℝ):ℂ)=
      ((-(hPair (hEmbed r s y z) (hEmbed R S Y Z)+
        boostPair (boostEmbed (boostRadius L r) (t/L)) (boostEmbed (boostRadius L R) (T/L))))/L^2:ℝ):=by
  rw [h_pair_exact,boost_pair_exact]
  unfold bulkZ
  rw [show t/L-T/L=(t-T)/L by ring]
  push_cast
  ring
def bulkScale(L r R:ℝ):ℝ:=boostRadius L r*boostRadius L R/L^2
def bulkH(L r R h e:ℝ):ℝ:=(r*R*h+e*L^2)/(boostRadius L r*boostRadius L R)
theorem radial_bounds {L r R:ℝ}(lp:0<L)(rp:L<r)(Rp:L<R):
    boostRadius L r*boostRadius L R≤r*R-L^2:=by
  have P:=radius_pos lp rp
  have Q:=radius_pos lp Rp
  have nr:0<r*R-L^2:=by
    nlinarith [mul_pos (sub_pos.mpr rp) (lp.trans Rp),mul_pos lp (sub_pos.mpr Rp)]
  have D:(r*R-L^2)^2-(boostRadius L r*boostRadius L R)^2=L^2*(r-R)^2:=by
    rw [mul_pow,radius_sq lp rp,radius_sq lp Rp]
    ring
  by_contra! C
  have K:=mul_pos (sub_pos.mpr C) (show 0<boostRadius L r*boostRadius L R+(r*R-L^2) by positivity)
  nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg (r-R))]
theorem bulk_h_ge_one {L r R h e:ℝ}(lp:0<L)(rp:L<r)(Rp:L<R)(H:1≤h)(E: -1≤e):
    1≤bulkH L r R h e:=by
  have B:0<boostRadius L r*boostRadius L R:=mul_pos (radius_pos lp rp) (radius_pos lp Rp)
  have A:=radial_bounds lp rp Rp
  unfold bulkH
  apply (le_div_iff₀ B).mpr
  nlinarith [mul_nonneg (mul_pos (lp.trans rp) (lp.trans Rp)).le (sub_nonneg.mpr H),
    mul_nonneg (show 0≤e+1 by linarith) (sq_nonneg L)]
theorem bulk_shift_factor {L r R h e:ℝ}(lp:0<L)(rp:L<r)(Rp:L<R)(z:ℂ):
    bulkZ L r R h z+(e:ℂ)=(bulkScale L r R:ℂ)*chord (bulkH L r R h e) z:=by
  unfold bulkZ bulkScale chord bulkH
  push_cast
  have l:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr lp.ne'
  have a:(boostRadius L r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (radius_pos lp rp).ne'
  have b:(boostRadius L R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (radius_pos lp Rp).ne'
  field_simp [l,a,b];ring
theorem scaled_slit {a:ℝ}{z:ℂ}(A:0<a)(Z:z∈Complex.slitPlane):(a:ℂ)*z∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff] at Z ⊢
  rcases Z with Z|Z
  · left;simpa [Complex.mul_re] using mul_pos A Z
  · right;simpa [Complex.mul_im] using mul_ne_zero A.ne' Z
theorem bulk_slit {L r R h:ℝ}(lp:0<L)(rp:L<r)(Rp:L<R)(H:1≤h){z:ℂ}(Z:z∈strip):
    bulkZ L r R h z-1∈Complex.slitPlane ∧ bulkZ L r R h z+1∈Complex.slitPlane:=by
  have S:0<bulkScale L r R:=div_pos (mul_pos (radius_pos lp rp) (radius_pos lp Rp)) (by positivity)
  have F(e:ℝ)(E:-1≤e):bulkZ L r R h z+(e:ℂ)∈Complex.slitPlane:=by
    rw [bulk_shift_factor lp rp Rp]
    exact scaled_slit S (chord_slit (bulk_h_ge_one lp rp Rp H E) Z)
  exact ⟨by simpa [sub_eq_add_neg] using F (-1) (by norm_num),by simpa using F 1 (by norm_num)⟩
#print axioms true_bulk_invariant
#print axioms bulk_slit
end AdS5CFT4.Gauge.Rindler
