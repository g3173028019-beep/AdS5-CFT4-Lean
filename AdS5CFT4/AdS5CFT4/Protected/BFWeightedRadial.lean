import AdS5CFT4.Protected.MixedExchangeGreen

/-! True six-dimensional auxiliary denominator moment with the two
radial Cartesian coordinates singled out. Coordinate permutations of
ordinary Lebesgue measure fix the isotropic kernel; the weighted
resolvent moments follow from the genuine contact mass integral. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
open Real MeasureTheory Set Filter Finset
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
abbrev V:=E (total 0)
abbrev I:=Fin (total 0)

def rho(y:V):ℝ:=∑i:Fin (aux 0),(y (index 0 (Sum.inl i)))^2

def radial(d M:ℝ)(y:V):ℝ:=(‖y‖^2+M)^(-d)

lemma mass4(M:ℝ)(hM:0<M):(∫y:V,radial 4 M y)=π^3/(6*M):=by
 have H:=centered (n:=total 0) (d:=4) hM (0:V)
 simp only [dist_zero_right] at H
 change (∫y:V,radial 4 M y)=_ at H
 have K:kernelMass (total 0) 4=π^3/6:=by
  rw [kernelMass_gamma _ (by norm_num [total,aux]:((total 0:ℕ):ℝ)/2<4)]
  norm_num [total,aux,Gamma_nat_eq_factorial]
 rw [H,K]
 norm_num [total,aux,Real.rpow_neg_one];ring

lemma mass5(M:ℝ)(hM:0<M):(∫y:V,radial 5 M y)=π^3/(24*M^2):=by
 have H:=centered (n:=total 0) (d:=5) hM (0:V)
 simp only [dist_zero_right] at H
 change (∫y:V,radial 5 M y)=_ at H
 have K:kernelMass (total 0) 5=π^3/24:=by
  rw [kernelMass_gamma _ (by norm_num [total,aux]:((total 0:ℕ):ℝ)/2<5)]
  norm_num [total,aux,Gamma_nat_eq_factorial]
 rw [H,K]
 norm_num [total,aux,rpow_neg_eq_inv_rpow,div_eq_mul_inv];ring

lemma radial4_L1(M:ℝ)(hM:0<M):Integrable (radial 4 M):=by
 apply Integrable.of_integral_ne_zero;rw [mass4 M hM];positivity
lemma radial5_L1(M:ℝ)(hM:0<M):Integrable (radial 5 M):=by
 apply Integrable.of_integral_ne_zero;rw [mass5 M hM];positivity

lemma norm_radial(M:ℝ)(hM:0<M)(y:V):‖y‖^2*radial 5 M y=radial 4 M y-M*radial 5 M y:=by
 unfold radial
 norm_num [rpow_neg_eq_inv_rpow]
 have H:0<‖y‖^2+M:=by positivity
 field_simp;ring
lemma norm_radial_L1(M:ℝ)(hM:0<M):Integrable (fun y:V=>‖y‖^2*radial 5 M y):=
 ((radial4_L1 M hM).sub ((radial5_L1 M hM).const_mul M)).congr (Eventually.of_forall fun y=>(norm_radial M hM y).symm)
lemma actual_norm_moment(M:ℝ)(hM:0<M):(∫y:V,‖y‖^2*radial 5 M y)=π^3/(8*M):=by
 simp_rw [norm_radial M hM]
 rw [integral_sub (radial4_L1 M hM) ((radial5_L1 M hM).const_mul M),integral_const_mul,mass4 M hM,mass5 M hM]
 field_simp;ring

lemma coordinate_sq_le(y:V)(i:I):y i^2≤‖y‖^2:=by
 rw [EuclideanSpace.real_norm_sq_eq]
 exact single_le_sum (fun j _=>sq_nonneg (y j)) (mem_univ i)
lemma coordinate_moment_L1(M:ℝ)(hM:0<M)(i:I):Integrable (fun y:V=>y i^2*radial 5 M y):=by
 apply (norm_radial_L1 M hM).mono' (by unfold radial;fun_prop)
 filter_upwards with y
 rw [Real.norm_of_nonneg (by unfold radial;positivity)]
 exact mul_le_mul_of_nonneg_right (coordinate_sq_le y i) (by unfold radial;positivity)

def permM(e:Equiv.Perm I):V≃ᵐ V:=
 ((MeasurableEquiv.toLp 2 (I→ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _:I=>ℝ) e)).trans (MeasurableEquiv.toLp 2 (I→ℝ))
lemma perm_preserving(e:Equiv.Perm I):MeasurePreserving (permM e) volume volume:=by
 unfold permM
 exact (PiLp.volume_preserving_toLp I).comp ((volume_measurePreserving_piCongrLeft (fun _:I=>ℝ) e).comp (PiLp.volume_preserving_ofLp I))
lemma perm_read(e:Equiv.Perm I)(x:V)(i:I):permM e x (e i)=x i:=by simp [permM,MeasurableEquiv.piCongrLeft]
lemma perm_norm_sq(e:Equiv.Perm I)(x:V):‖permM e x‖^2=‖x‖^2:=by
 simp only [EuclideanSpace.real_norm_sq_eq]
 rw [←Equiv.sum_comp e];simp only [perm_read]

lemma coordinate_equal(M:ℝ)(i j:I):
 (∫y:V,y i^2*radial 5 M y)=∫y:V,y j^2*radial 5 M y:=by
 let e:Equiv.Perm I:=Equiv.swap i j
 have H:= (perm_preserving e).integral_comp' (fun y:V=>y j^2*radial 5 M y)
 have E(y:V):(permM e y) j^2*radial 5 M (permM e y)=y i^2*radial 5 M y:=by
  rw [←show e i=j from Equiv.swap_apply_left i j,perm_read]
  unfold radial;rw [perm_norm_sq]
 simp_rw [E] at H;exact H

theorem coordinate_moment(M:ℝ)(hM:0<M)(i:I):(∫y:V,y i^2*radial 5 M y)=π^3/(48*M):=by
 have E:(∫y:V,‖y‖^2*radial 5 M y)=∑j:I,∫y:V,y j^2*radial 5 M y:=by
  simp_rw [EuclideanSpace.real_norm_sq_eq,sum_mul]
  rw [integral_finsetSum _ (fun j _=>coordinate_moment_L1 M hM j)]
 simp_rw [coordinate_equal M _ i] at E
 rw [actual_norm_moment M hM,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E
 norm_num [total,aux] at E
 rw [show π^3/(8*M)=6*(π^3/(48*M)) by ring] at E
 linarith only [E]

theorem rho_moment(M:ℝ)(hM:0<M):(∫y:V,rho y*radial 5 M y)=π^3/(24*M):=by
 unfold rho;simp_rw [sum_mul]
 rw [integral_finsetSum _ (fun i _=>coordinate_moment_L1 M hM (index 0 (Sum.inl i)))]
 simp_rw [coordinate_moment M hM]
 norm_num [aux,nsmul_eq_mul]
 ring

#print axioms coordinate_moment
#print axioms rho_moment
end AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
