import AdS5CFT4.Localization.MixedF1Param
/-! Selected tangential Hessian leg: true Feynman identity for A⁴ B,
arising from the differentiated ambient Δ=2 source. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.MixedF1

def fp4(A B u:ℝ):ℝ:=4*u^3/(den A B u)^5
def prim4(A B u:ℝ):ℝ:=u^4/(B*(den A B u)^4)
theorem prim4_D{A B:ℝ}(P:0<A)(Q:0<B){u:ℝ}(H:u∈Icc (0:ℝ) 1):
    HasDerivAt (prim4 A B) (fp4 A B u) u:=by
  have D:HasDerivAt (den A B) (A-B) u:=by
    unfold den
    convert ((hasDerivAt_id' u).mul_const A).add (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).mul_const B) using 1 <;> ring
  have E:=den_pos P Q H
  apply ((hasDerivAt_pow 4 u).div ((D.pow 4).const_mul B) (mul_ne_zero Q.ne' (pow_ne_zero _ E.ne'))).congr_deriv
  unfold fp4
  simp only [Nat.reduceSub,Nat.cast_ofNat,Pi.pow_apply]
  field_simp [Q.ne',E.ne']
  unfold den;ring
theorem fp4_cont{A B:ℝ}(P:0<A)(Q:0<B):ContinuousOn (fp4 A B) (Icc 0 1):=by
  have C:Continuous (den A B):=by unfold den;fun_prop
  exact (continuous_const.mul (continuous_id.pow 3)).continuousOn.div (C.pow 5).continuousOn (fun u H↦by change den A B u^5≠0;exact pow_ne_zero 5 (den_pos P Q H).ne')
theorem fp4_actual{A B:ℝ}(P:0<A)(Q:0<B):
    (∫u:ℝ in Ioo 0 1,fp4 A B u)=1/(A^4*B):=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have E:IntervalIntegrable (fp4 A B) volume 0 1:=ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one];exact fp4_cont P Q)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu↦prim4_D P Q (by simpa [uIcc_of_le zero_le_one] using hu)) E]
  unfold prim4 den
  norm_num;ring

/-- The actual two flat second derivatives of s(z,t)=z²/(z²+t²+r²)².
The conformal AdS₂ Laplacian is z² times their sum. -/
def source(r z t:ℝ):ℝ:=z^2/(legA r z t)^2
def sourceDz(r z t:ℝ):ℝ:=2*z/(legA r z t)^2-4*z^3/(legA r z t)^3
def sourceDt(r z t:ℝ):ℝ:= -(4*t*z^2)/(legA r z t)^3
theorem source_dz{r:ℝ}(R:0<r)(z t:ℝ):HasDerivAt (fun x↦source r x t) (sourceDz r z t) z:=by
  have H:0<legA r z t:=by unfold legA;positivity
  have D:HasDerivAt (fun x↦legA r x t) (2*z) z:=by unfold legA;simpa using ((hasDerivAt_pow 2 z).add_const (t^2)).add_const (r^2)
  apply ((hasDerivAt_pow 2 z).div (D.pow 2) (pow_ne_zero _ H.ne')).congr_deriv
  unfold sourceDz
  simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.pow_apply]
  field_simp [H.ne'];ring
theorem source_dt{r:ℝ}(R:0<r)(z t:ℝ):HasDerivAt (source r z) (sourceDt r z t) t:=by
  have H:0<legA r z t:=by unfold legA;positivity
  have D:HasDerivAt (legA r z) (2*t) t:=by unfold legA;simpa using (((hasDerivAt_pow 2 t).const_add (z^2)).add_const (r^2))
  apply ((hasDerivAt_const t (z^2)).div (D.pow 2) (pow_ne_zero _ H.ne')).congr_deriv
  unfold sourceDt
  simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.pow_apply,zero_mul,zero_sub]
  field_simp [H.ne'];ring
theorem source_dzz{r:ℝ}(R:0<r)(z t:ℝ):HasDerivAt (fun x↦sourceDz r x t)
    (2/(legA r z t)^2-20*z^2/(legA r z t)^3+24*z^4/(legA r z t)^4) z:=by
  have H:0<legA r z t:=by unfold legA;positivity
  have D:HasDerivAt (fun x↦legA r x t) (2*z) z:=by unfold legA;simpa using ((hasDerivAt_pow 2 z).add_const (t^2)).add_const (r^2)
  apply ((((hasDerivAt_id' z).const_mul 2).div (D.pow 2) (pow_ne_zero _ H.ne')).sub (((hasDerivAt_pow 3 z).const_mul 4).div (D.pow 3) (pow_ne_zero _ H.ne'))).congr_deriv
  simp only [id,one_mul,Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.pow_apply]
  field_simp [H.ne'];ring
theorem source_dtt{r:ℝ}(R:0<r)(z t:ℝ):HasDerivAt (sourceDt r z)
    (-(4*z^2)/(legA r z t)^3+24*t^2*z^2/(legA r z t)^4) t:=by
  have H:0<legA r z t:=by unfold legA;positivity
  have D:HasDerivAt (legA r z) (2*t) t:=by unfold legA;simpa using (((hasDerivAt_pow 2 t).const_add (z^2)).add_const (r^2))
  apply (((((hasDerivAt_id' t).const_mul 4).mul_const (z^2)).neg).div (D.pow 3) (pow_ne_zero _ H.ne')).congr_deriv
  simp only [id,one_mul,Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.pow_apply,Pi.neg_apply]
  field_simp [H.ne'];ring
theorem flat_lap{r:ℝ}(R:0<r)(z t:ℝ):
    deriv (fun x↦sourceDz r x t) z+deriv (sourceDt r z) t=
    2/(legA r z t)^2-24*r^2*z^2/(legA r z t)^4:=by
  rw [(source_dzz R z t).deriv,(source_dtt R z t).deriv]
  have H:0<legA r z t:=by unfold legA;positivity
  field_simp [H.ne'];unfold legA;ring
#print axioms fp4_actual
#print axioms flat_lap
end AdS5CFT4.Localization.MixedF1
