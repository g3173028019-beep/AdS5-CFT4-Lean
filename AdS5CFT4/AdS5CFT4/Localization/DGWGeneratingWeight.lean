import AdS5CFT4.Localization.DGWGeneratingJets
/-! # Actual fractional-power weight and logarithmic jets
The two branch factors are strictly positive near z=0 for t>0.
Work on that real open patch so no complex square-root branch
or arbitrary analytic continuation is silently assigned. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra
def W(t z:ℝ):ℝ:=(3/2)*(A z)^(-3/2:ℝ)*(D t z)^(-7/2:ℝ)
def ht(t z:ℝ):ℝ:= -(7/2)*(Dt t z/D t z)
def hz(t z:ℝ):ℝ:=3/(2*A z)-(7/2)*(Dz t/D t z)
def htt(t z:ℝ):ℝ:= -(7/2)*((Dtt z*D t z-(Dt t z)^2)/(D t z)^2)
def hzz(t z:ℝ):ℝ:=3/(2*(A z)^2)+(7/2)*((Dz t)^2/(D t z)^2)

theorem W_t{t z:ℝ}(B:0<D t z):HasDerivAt (fun v↦W v z) (W t z*ht t z) t:=by
  have U:HasDerivAt (fun v↦(D v z)^(-7/2:ℝ))
      (Dt t z*(-7/2)*(D t z)^(-7/2-1:ℝ)) t:=by
    convert (D_t t z).rpow_const (p:=(-7/2:ℝ)) (Or.inl B.ne') using 1 <;>ring
  have C:=U.const_mul ((3/2)*(A z)^(-3/2:ℝ))
  apply C.congr_deriv
  unfold W ht
  rw [Real.rpow_sub B,Real.rpow_one]
  ring

theorem W_z{t z:ℝ}(H:0<A z)(B:0<D t z):
    HasDerivAt (W t) (W t z*hz t z) z:=by
  have U:HasDerivAt (fun v↦(A v)^(-3/2:ℝ))
      ((-1:ℝ)*(-3/2)*(A z)^(-3/2-1:ℝ)) z:=by
    convert (A_D z).rpow_const (p:=(-3/2:ℝ)) (Or.inl H.ne') using 1 <;>ring
  have V:HasDerivAt (fun v↦(D t v)^(-7/2:ℝ))
      (Dz t*(-7/2)*(D t z)^(-7/2-1:ℝ)) z:=by
    convert (D_z t z).rpow_const (p:=(-7/2:ℝ)) (Or.inl B.ne') using 1 <;>ring
  apply (((U.const_mul (3/2)).fun_mul V)).congr_deriv
  unfold W hz
  rw [Real.rpow_sub H,Real.rpow_sub B,Real.rpow_one,Real.rpow_one]
  ring

theorem ht_t{t z:ℝ}(B:0<D t z):HasDerivAt (fun v↦ht v z) (htt t z) t:=by
  have E:=((Dt_t t z).fun_div (D_t t z) B.ne').const_mul (-(7/2:ℝ))
  apply E.congr_deriv
  unfold htt
  ring
theorem hz_z{t z:ℝ}(H:0<A z)(B:0<D t z):
    HasDerivAt (hz t) (hzz t z) z:=by
  have I:= (hasDerivAt_const z (3:ℝ)).fun_div ((A_D z).const_mul 2) (by positivity)
  have J:= ((hasDerivAt_const z (Dz t)).fun_div (D_z t z) B.ne').const_mul (7/2)
  have E:=I.fun_sub J
  apply E.congr_deriv
  unfold hzz
  field_simp [H.ne',B.ne']
  <;>ring
#print axioms W_t
#print axioms W_z
#print axioms ht_t
#print axioms hz_z
end AdS5CFT4.Localization.DGWGeneratingAlgebra
