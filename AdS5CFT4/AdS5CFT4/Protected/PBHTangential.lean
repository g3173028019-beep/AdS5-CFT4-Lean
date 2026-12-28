import AdS5CFT4.Protected.PBHMetric

/-! Exact tangential FG transformation under the actual
PBH vector constructed by radial integration. On the original
coordinate metric, normalized Lie derivative is 2σ g−zσ∂_z g
plus the genuine boundary-coordinate Lie derivative along ξ_T.
This holds for arbitrary local z-dependence under stated smooth
coordinate jets, not just an expansion matching Weyl weights. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real Matrix Finset
open scoped BigOperators

def DzG(D:LocalFG)(z:ℝ)(x:X)(i j:B):ℝ:=deriv (fun t=>D.g t x i j) z
def boundaryLie(D:LocalFG)(z:ℝ)(x:X)(i j:B):ℝ:=∑k:B,(
    XiT D z x k*Dx (fun y=>D.g z y i j) x k+
    D.g z x k j*Dx (fun y=>XiT D z y k) x i+
    D.g z x i k*Dx (fun y=>XiT D z y k) x j)
lemma tangentialG_radial_jet(D:LocalFG)(L z:ℝ)(hz:0<z)(x:X)(i j:B):
    HasDerivAt (fun r=>bulkMetric D L r x (tang i) (tang j))
      (-2*L^2/z^3*D.g z x i j+warp L z*DzG D z x i j) z:=by
  have H:=(warp_jet L z hz).mul (D.radial_diff z x i j).hasDerivAt
  exact H
lemma tangentialG_spatial(D:LocalFG)(L z:ℝ)(x:X)(i j k:B):
    Dx (fun y=>bulkMetric D L z y (tang i) (tang j)) x k=warp L z*Dx (fun y=>D.g z y i j) x k:=by
  unfold Dx
  exact ((D.spatial_diff z x i j k).hasDerivAt.const_mul (warp L z)).deriv

theorem actual_tangential_Lie(D:LocalFG)(L z:ℝ)(hz:0<z)(x:X)(i j:B):
    Lie D L z x (tang i) (tang j)=warp L z*(2*D.sigma x*D.g z x i j-z*D.sigma x*DzG D z x i j+boundaryLie D z x i j):=by
  unfold Lie
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique] -- unit radial slot
  simp only [xi,bulkMetric,coordPartial,radial,tang,zero_mul,mul_zero,add_zero,zero_add]
  rw [show deriv (fun r=>warp L r*D.g r x i j) z= -2*L^2/z^3*D.g z x i j+warp L z*DzG D z x i j from (tangentialG_radial_jet D L z hz x i j).deriv]
  have S:∀k:B,Dx (fun y=>warp L z*D.g z y i j) x k=warp L z*Dx (fun y=>D.g z y i j) x k:=fun k=>tangentialG_spatial D L z x i j k
  simp_rw [S]
  unfold boundaryLie
  have H:(∑k:B,(XiT D z x k*(warp L z*Dx (fun y=>D.g z y i j) x k)+warp L z*D.g z x k j*Dx (fun y=>XiT D z y k) x i+
      warp L z*D.g z x i k*Dx (fun y=>XiT D z y k) x j))=
      ∑k:B,warp L z*(XiT D z x k*Dx (fun y=>D.g z y i j) x k+D.g z x k j*Dx (fun y=>XiT D z y k) x i+D.g z x i k*Dx (fun y=>XiT D z y k) x j):=by
    apply sum_congr rfl;intro k _;ring
  rw [H,←Finset.mul_sum]
  unfold XiR warp;field_simp [hz.ne'];ring

theorem normalized_PBH(D:LocalFG)(L z:ℝ)(hL:0<L)(hz:0<z)(x:X)(i j:B):
    Lie D L z x (tang i) (tang j)/warp L z=2*D.sigma x*D.g z x i j-z*D.sigma x*DzG D z x i j+boundaryLie D z x i j:=by
  rw [actual_tangential_Lie D L z hz x i j]
  have H:warp L z≠0:=by unfold warp;positivity
  field_simp [H]
#print axioms actual_tangential_Lie
#print axioms normalized_PBH
end AdS5CFT4.Protected.PBH
