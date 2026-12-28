import AdS5CFT4.SUSY.RieszClusterCurvaturePhysical
/-! Exact measured transition formula for the non-Abelian curvature in the
pointwise Hermitian eigenframe. Intermediate energies are strictly outside
the isolated cluster; the denominators are both genuine cross-gap energies.
There is no singular denominator between the two in-cluster external states. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma indicator_binary(c w:ℂ)(r:ℝ):indicator c w r=0 ∨ indicator c w r=1:=by
  unfold indicator
  split_ifs <;> simp

lemma kernel_in_out(c x y:ℂ)(r:ℝ)(Ix:indicator c x r=1)(Iy:indicator c y r=0):
    x≠y ∧ clusterKernel c x y r=(x-y)⁻¹:=by
  have N:x≠y:=by intro E;rw [E,Iy] at Ix;norm_num at Ix
  exact ⟨N,by simp [clusterKernel,N,Ix,Iy]⟩

lemma kernel_out_in(c x y:ℂ)(r:ℝ)(Ix:indicator c x r=0)(Iy:indicator c y r=1):
    x≠y ∧ clusterKernel c x y r=(y-x)⁻¹:=by
  have N:x≠y:=by intro E;rw [E,Iy] at Ix;norm_num at Ix
  refine ⟨N,?_⟩
  rw [clusterKernel,if_neg N,Ix,Iy,zero_sub,neg_div,one_div,←inv_neg,neg_sub]

lemma rotate_subtract{H:Mat J}(h:H.IsHermitian)(A B:Mat J):rotate h (A-B)=rotate h A-rotate h B:=by
  simp only [rotate,mul_sub,sub_mul]

def sourceScale:ℂ:= -(2*(Real.pi:ℂ)^2)

lemma actual_rotated_marginal{H:Mat J}(h:H.IsHermitian)(C:Mat J)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r)(i j:J):
    rotate h (marginalTangent H C c r) i j=
      sourceScale*rotate h C i j*clusterKernel c (h.eigenvalues i) (h.eigenvalues j) r:=by
  have E:marginalTangent H C c r=sourceScale • response H C H c r:=by
    ext a b
    simp [marginalTangent,sourceScale,Complex.real_smul]
  rw [E,rotate_smul,Matrix.smul_apply,actual_response_entry h C c r hr G]
  ring

def indicatorIndex{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)(i:J):ℂ:=indicator c (h.eigenvalues i) r

theorem actual_curvature_entry_kernel{H:Mat J}(h:H.IsHermitian)(Cx Cy:Mat J)(c:ℂ)(r:ℝ)
    (hr:0<r)(G:∀i,(h.eigenvalues i:ℂ)∉sphere c r)(a b:J):
    rotate h (marginalCurvature H Cx Cy c r) a b=
      indicatorIndex h c r a*indicatorIndex h c r b*sourceScale^2*
      ∑k,(rotate h Cx a k*rotate h Cy k b-rotate h Cy a k*rotate h Cx k b)*
        clusterKernel c (h.eigenvalues a) (h.eigenvalues k) r*
        clusterKernel c (h.eigenvalues k) (h.eigenvalues b) r:=by
  unfold marginalCurvature clusterCurvature
  simp only [rotate_mul,rotate_subtract,actual_projection_entries h c r hr G]
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Matrix.sub_apply,Matrix.mul_apply,actual_rotated_marginal h _ _ _ hr G]
  unfold indicatorIndex
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem actual_interior_curvature{H:Mat J}(h:H.IsHermitian)(Cx Cy:Mat J)(c:ℂ)(r:ℝ)
    (hr:0<r)(G:∀i,(h.eigenvalues i:ℂ)∉sphere c r)(a b:J)
    (Ia:indicatorIndex h c r a=1)(Ib:indicatorIndex h c r b=1):
    rotate h (marginalCurvature H Cx Cy c r) a b=
      sourceScale^2*∑k∈Finset.univ.filter (fun k:J=>indicatorIndex h c r k=0),
      (rotate h Cx a k*rotate h Cy k b-rotate h Cy a k*rotate h Cx k b)/
        (((h.eigenvalues a:ℂ)-(h.eigenvalues k:ℂ))*((h.eigenvalues b:ℂ)-(h.eigenvalues k:ℂ))):=by
  classical
  rw [actual_curvature_entry_kernel h Cx Cy c r hr G a b,Ia,Ib,one_mul,one_mul,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rcases indicator_binary c (h.eigenvalues k) r with O|I
  · have K:indicatorIndex h c r k=0:=O
    rw [if_pos K,(kernel_in_out c _ _ r Ia O).2,(kernel_out_in c _ _ r O Ib).2]
    rw [div_eq_mul_inv,mul_inv]
    ring
  · have K:indicatorIndex h c r k≠0:=by unfold indicatorIndex;rw [I];norm_num
    rw [if_neg K,same_side_zero c _ _ r (Ia.trans I.symm),mul_zero,zero_mul]

theorem actual_exterior_curvature{H:Mat J}(h:H.IsHermitian)(Cx Cy:Mat J)(c:ℂ)(r:ℝ)
    (hr:0<r)(G:∀i,(h.eigenvalues i:ℂ)∉sphere c r)(a b:J)
    (O:indicatorIndex h c r a=0 ∨ indicatorIndex h c r b=0):
    rotate h (marginalCurvature H Cx Cy c r) a b=0:=by
  rw [actual_curvature_entry_kernel h Cx Cy c r hr G]
  rcases O with O|O <;> simp [O]

#print axioms actual_curvature_entry_kernel
#print axioms actual_interior_curvature
#print axioms actual_exterior_curvature
end AdS5CFT4.SUSY.Riesz
