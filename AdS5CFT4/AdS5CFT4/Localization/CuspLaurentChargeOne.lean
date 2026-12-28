import AdS5CFT4.Localization.CuspLaurentNorm
/-! Independent true charge-one selection: the actual QSC
3×3 Laurent determinant equals precisely the localization
degree-one monic Gram polynomial in X=g(z−z⁻¹), including
its finite-area constant. This uses the compact contour
reflection and actual moment integral; no integrability
formula used to choose the mean. -/
noncomputable section
open Complex MeasureTheory Matrix Finset Set
namespace AdS5CFT4.Localization.CuspLaurent
open SchurGas

lemma zero_moment_one(g a:ℝ):moment g a 1=0:=by simpa [read,moment] using odd_orthogonality g a (1:Polynomial ℂ)
lemma moment_two(g a:ℝ):moment g a 2=moment g a 0:=by simpa [read,moment] using shifted_norm g a (1:Polynomial ℂ)
lemma bessel_zero{g:ℝ}(G:g≠0)(a:ℝ):bessel g a 0=0:=by rw [fourier_moment G,sub_zero,zero_moment_one,mul_zero]
lemma bessel_reverse{g:ℝ}(G:g≠0)(a:ℝ):bessel g a (-1)=bessel g a 1:=by
  rw [fourier_moment G a (-1),fourier_moment G a 1]
  rw [show (1-(-1):ℤ)=2 by decide,sub_self,moment_two]
lemma m_two{g:ℝ}(G:g≠0)(a:ℝ):M 2 g a=(bessel g a 1)^2:=by
  change (toeplitz 2 (bessel g a)).det=_
  rw [Matrix.det_fin_two]
  unfold toeplitz
  norm_num [bessel_zero G a,pow_two]
lemma raw_one{g:ℝ}(G:g≠0)(a u:ℝ):
    rawP 1 g a u=(bessel g a 1)^2*minusWave u+bessel g a 1*bessel g a 2:=by
  change ((toeplitz 3 (bessel g a)).updateRow (Fin.last 2) (fun j↦char ((j.val:ℤ)-1) u)).det=_
  rw [Matrix.det_fin_three]
  unfold toeplitz
  norm_num [Matrix.updateRow,Matrix.of_apply,Fin.last,minusWave,bessel_zero G a,bessel_reverse G a,char_zero]
  ring
lemma nondegenerate_one{g:ℝ}(G:g≠0){a:ℝ}(H:moment g a 0≠0):
    M 2 g a≠0:=by
  rw [m_two G,fourier_moment G,sub_self]
  exact pow_ne_zero _ (mul_ne_zero (factor_ne_zero G) H)
def meanX(g a:ℝ):ℂ:=(∫u,density g a u*variableX g u ∂circle)/moment g a 0
lemma mean_eq(g a:ℝ):meanX g a= -(g:ℂ)*moment g a (-1)/moment g a 0:=by
  unfold meanX
  have E(u:ℝ):density g a u*variableX g u=(g:ℂ)*(char 1 u*density g a u)-
       (g:ℂ)*(char (-1) u*density g a u):=by unfold variableX minusWave;ring
  have I(k:ℤ):Integrable (fun u↦char k u*density g a u) circle:=by
    have C:Continuous (fun u↦char k u*density g a u):=by unfold density variableX minusWave wave;fun_prop
    unfold circle
    exact IntegrableOn.mono_set (C.continuousOn.integrableOn_compact isCompact_Icc) Ioc_subset_Icc_self
  simp_rw [E]
  rw [integral_sub ((I 1).const_mul _) ((I (-1)).const_mul _),integral_const_mul,integral_const_mul,
      ←moment,←moment,zero_moment_one,mul_zero,zero_sub,neg_mul]
theorem genuine_charge_one_dictionary{g:ℝ}(G:g≠0){a:ℝ}(H:moment g a 0≠0)(u:ℝ):
    (g:ℂ)*P 1 g a u=variableX g u-meanX g a:=by
  unfold P variableX
  rw [raw_one G,m_two G,mean_eq]
  have B:bessel g a 1≠0:=by rw [fourier_moment G,sub_self];exact mul_ne_zero (factor_ne_zero G) H
  have Q:bessel g a 2/bessel g a 1=moment g a (-1)/moment g a 0:=by
    rw [fourier_moment G a 2,fourier_moment G a 1]
    norm_num
    field_simp [factor_ne_zero G,H]
  rw [show ((bessel g a 1)^2*minusWave u+bessel g a 1*bessel g a 2)/(bessel g a 1)^2=
      minusWave u+bessel g a 2/bessel g a 1 by field_simp [B]]
  rw [Q]
  ring
#print axioms genuine_charge_one_dictionary
end AdS5CFT4.Localization.CuspLaurent
