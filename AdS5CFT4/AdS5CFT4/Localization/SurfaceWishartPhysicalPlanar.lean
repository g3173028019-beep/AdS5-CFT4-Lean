import AdS5CFT4.Localization.SurfaceWishartBlock
/-! The actual physical local off-Levi covariance has imaginary
Gaussian amplitude σ=ig/(4π). With lam=g²N fixed, the genuine
normalized arbitrary even trace therefore has the signed physical
planar polynomial (not a positive spectral interpretation of the
imaginary renormalized covariance). -/
noncomputable section
open Real Complex Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceWishart

def physicalScale(lam:ℝ)(N:ℕ):ℂ:=Complex.I*(Real.sqrt lam/(4*Real.pi*Real.sqrt (N:ℝ)):ℝ)
lemma scale_square{lam:ℝ}(L:0≤lam){N:ℕ}(N0:0<N):
    physicalScale lam N ^ 2=(-lam/(16*Real.pi^2*N):ℝ):=by
  unfold physicalScale
  rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
  have E:(Real.sqrt lam/(4*Real.pi*Real.sqrt (N:ℝ)))^2=lam/(16*Real.pi^2*N):=by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt L,sq_sqrt (by positivity : 0≤(N:ℝ))]
    ring
  rw [E]
  push_cast
  ring
def physicalMoment(m n k N:ℕ)(lam:ℝ):ℝ:=(surfaceMoment m n k (physicalScale lam N)).re/N
theorem physical_exact{m n k N:ℕ}(K:0<k)(N0:0<N){lam:ℝ}(L:0≤lam):
    physicalMoment m n k N lam=
      2*(-lam/(16*Real.pi^2))^k*((moment m n k).re/(N:ℝ)^(k+1)):=by
  unfold physicalMoment
  rw [actual_surface K,pow_mul,scale_square L N0]
  have S:(2:ℂ)*((-lam/(16*Real.pi^2*N):ℝ):ℂ)^k=((2*(-lam/(16*Real.pi^2*N))^k:ℝ):ℂ):=by push_cast;ring
  rw [S]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [show -lam/(16*Real.pi^2*N)=(-lam/(16*Real.pi^2))/(N:ℝ) by ring,div_pow,pow_succ]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne']
  ring
theorem physical_limit(m n:ℕ→ℕ){α β lam:ℝ}(L:0≤lam)(M:Tendsto (fun N:ℕ↦(m N:ℝ)/N) atTop (𝓝 α))
    (Nlim:Tendsto (fun N:ℕ↦(n N:ℝ)/N) atTop (𝓝 β)){k:ℕ}(K:0<k):
    Tendsto (fun N↦physicalMoment (m N) (n N) k N lam) atTop
      (𝓝 (2*(-lam/(16*Real.pi^2))^k*planarMoment k α β)):=by
  apply ((normalized_limit m n M Nlim K).const_mul (2*(-lam/(16*Real.pi^2))^k)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  exact (physical_exact K N0 L).symm
#print axioms physical_limit
end AdS5CFT4.Localization.SurfaceWishart
