import AdS5CFT4.Localization.GiantOrientationCurvature
/-! Independent bulk input: Biswas--Gaiotto--Lahiri--Minwalla,
hep-th/0606087v3, (31),(32) and Appendix F evaluate the true D3
DBI+WZ symplectic form on c⋅Z−1=0 with |c|>1, x=|c|².
We check its exterior tensor on the maximal orientation chart
c=R(1,z1,z2) as R grows (the affine offset 1/R vanishes).
The supplied D3 form is physical input, not inferred from the CFT kernel.
-/
noncomputable section
open Complex Filter
open scoped Classical ComplexConjugate Topology
namespace AdS5CFT4.Localization.GiantOrientation
open AdS5CFT4.Protected WickReal.Frame
def fBI(N:ℕ)(x:ℝ):ℝ:=2*N*((x⁻¹)^2-(x⁻¹)^3)
def fWZ(N:ℕ)(x:ℝ):ℝ:=2*N*(x⁻¹-2*(x⁻¹)^2+(x⁻¹)^3)
def fFull(N:ℕ)(x:ℝ):ℝ:=2*N*(x⁻¹-(x⁻¹)^2)
lemma sum_sources(N:ℕ)(x:ℝ):fBI N x+fWZ N x=fFull N x:=by unfold fBI fWZ fFull;ring
lemma full_jet(N:ℕ){x:ℝ}(X:x≠0):
    HasDerivAt (fFull N) (2*N*(-(x⁻¹)^2+2*(x⁻¹)^3)) x:=by
  have J:=hasDerivAt_inv X
  convert ((J.sub (J.pow 2)).const_mul (2*(N:ℝ))) using 1
  · rfl
  · norm_num [←inv_pow]
    field_simp [X]
    <;> ring
    <;> simp
def actualForm(N:ℕ)(c U V:Mode):ℝ:=
  fFull N (pairing c c).re*(pairing U V).im+
  deriv (fFull N) (pairing c c).re*(conj (pairing c U)*pairing c V).im
def scaled(R:ℝ)(a:Mode):Mode:=fun i↦(R:ℂ)*a i
lemma pair_scaled(R:ℝ)(a b:Mode):
    pairing (scaled R a) (scaled R b)=(R:ℂ)^2*pairing a b:=by
  unfold pairing scaled
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [map_mul]
  ring
lemma chart_tangent(z u:Chart):pairing (chart z) (tangent u)=H z u:=by
  simp [pairing,chart,tangent,Fin.sum_univ_three,H]
lemma tangent_pair(u v:Chart):pairing (tangent u) (tangent v)=H u v:=by
  simp [pairing,tangent,Fin.sum_univ_three,H]
def pulled(N:ℕ)(R:ℝ)(z u v:Chart):ℝ:=
  actualForm N (scaled R (chart z)) (scaled R (tangent u)) (scaled R (tangent v))
lemma physical_radius(R:ℝ)(z:Chart):
    (pairing (scaled R (chart z)) (scaled R (chart z))).re=R^2*norm2 z:=by
  rw [pair_scaled,chart_self]
  norm_cast
lemma physical_pullback(N:ℕ){R:ℝ}(R0:R≠0)(z u v:Chart):
    pulled N R z u v=
      2*N*(1/norm2 z-1/(R^2*norm2 z^2))*(H u v).im+
      2*N*(-1/norm2 z^2+2/(R^2*norm2 z^3))*(conj (H z u)*H z v).im:=by
  have E:(R^2*norm2 z)≠0:=mul_ne_zero (pow_ne_zero _ R0) (positive z).ne'
  unfold pulled actualForm
  rw [physical_radius,(full_jet N E).deriv]
  simp only [pair_scaled,chart_tangent,tangent_pair,map_mul,map_pow,Complex.conj_ofReal]
  push_cast
  rw [show ((R:ℂ)^2*conj (H z u)*((R:ℂ)^2*H z v)) =
    (R:ℂ)^4*(conj (H z u)*H z v) by ring]
  simp only [←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  unfold fFull
  field_simp [R0,(positive z).ne']
  <;> ring
#print axioms physical_pullback
end AdS5CFT4.Localization.GiantOrientation
