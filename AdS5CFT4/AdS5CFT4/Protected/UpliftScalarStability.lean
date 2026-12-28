import AdS5CFT4.Protected.UpliftBFMass
import AdS5CFT4.Protected.UpliftTransverseSpace
import AdS5CFT4.Protected.UpliftGeodesicVolume
/-! # Fourteen genuine positive-unimodular scalar directions violate the AdS5 BF bound
The nonlinear 10d-inspired scalar potential has a second, SO(5)-invariant
stationary point. A singlet-only assessment would miss the instability.
The perturbation is an actual positive symmetric matrix at every real t,
with determinant exactly one. It is not an instability of N=4 SYM or
of its round maximally supersymmetric compactification. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators NormedSpace
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
def extendFive (A:SymMat5):Mat:=fun i j=>Fin.cases 0 (fun k=>Fin.cases 0 (fun l=>A k l) j) i
lemma extend_supported (A:SymMat5):supported (extendFive A):=by
  constructor
  · intro i;rfl
  · intro i;refine Fin.cases rfl (fun k=>?_) i;rfl
lemma extend_trace (A:SymMat5):(extendFive A).trace=A.trace:=by
  change (∑ i,extendFive A i i)=_;rw [Fin.sum_univ_succ];simp [extendFive,trace]
lemma extend_sym {A:SymMat5} (s:A.IsSymm):(extendFive A).IsSymm:=by
  ext i j;refine Fin.cases ?_ (fun k=>?_) i <;> refine Fin.cases ?_ (fun l=>?_) j
  · rfl
  · rfl
  · rfl
  · exact s.apply k l
def polarize (c:PolarCoord→ℝ):Mat:=extendFive (transverseChart.symm c).1
theorem polarize_injective:Function.Injective polarize:=by
  intro c d h;apply transverseChart.symm.injective;apply Subtype.ext;ext i j
  exact congrArg (fun X:Mat=>X i.succ j.succ) h
lemma norm_quadratic (X:Mat) (s:X.IsSymm):(X*X).trace=∑ i,∑ j,(X i j)^2:=by
  change (∑ i,(X*X) i i)=_;apply Finset.sum_congr rfl;intro i _
  rw [Matrix.mul_apply];apply Finset.sum_congr rfl;intro j _;rw [s.apply i j,pow_two]
lemma norm_positive {X:Mat} (s:X.IsSymm) (z:X≠0):0<(X*X).trace:=by
  obtain ⟨i,j,e⟩:∃i j,X i j≠0:=by by_contra! h;apply z;ext i j;exact h i j
  rw [norm_quadratic X s]
  apply Finset.sum_pos' (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  refine ⟨i,Finset.mem_univ _,?_⟩
  apply Finset.sum_pos' (fun _ _=>sq_nonneg _);exact ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero e⟩
lemma positive_curve {T X:Mat} (p:T.PosDef) (s:X.IsSymm) (c:Commute T X) (r:ℝ):
    (geodesic T X r).PosDef:=by
  let Y:=exp ((r/2) • X)
  have unit:IsUnit Y:=Matrix.isUnit_exp _
  have Ysym:Yᴴ=Y:=by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.IsSymm.exp (by unfold Matrix.IsSymm;rw [transpose_smul,s.eq])
  have CY:Commute T Y:=(c.smul_right (r/2)).exp_right
  have dbl:(r/2) • X+(r/2) • X=r • X:=by rw [←add_smul];congr 1;ring
  have eq:Y*Y=exp (r • X):=by rw [←dbl,Matrix.exp_add_of_commute _ _ (Commute.refl _)]
  have S:=p.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit unit)
  rw [Ysym,←CY.eq,Matrix.mul_assoc,eq] at S;exact S
/-- The numerical coefficient of each actual nonzero fluctuation is determined by its
Hessian divided by its positive kinetic metric, not picked from a spectrum table. -/
theorem genuine_fourteen (c:PolarCoord→ℝ) (nz:polarize c≠0):
    let T:=singlet so5Point
    let X:=polarize c
    Fintype.card PolarCoord=14 ∧ (∀ r:ℝ,(geodesic T X r).PosDef ∧ (geodesic T X r).det=1) ∧
      0<(X*X).trace/2 ∧
      lSq T*deriv (deriv (fun t=>potential (geodesic T X t))) 0/((X*X).trace/2)= -16/3:=by
  let X:=polarize c;let T:=singlet so5Point
  let b:=Real.exp (-so5Point)
  have S:supported X:=extend_supported _
  have h:X.trace=0:=by unfold X polarize;rw [extend_trace];exact (transverseChart.symm c).2.2
  have xs:X.IsSymm:=extend_sym (transverseChart.symm c).2.1
  have npos:=norm_positive xs nz
  have t:T=squash (3*b) b:=by unfold T singlet b;rw [so5_ratio]
  have comm:Commute T X:=by rw [t];exact (block_mul S _ _).1.trans (block_mul S _ _).2.symm
  refine ⟨number_transverse,fun r=>⟨positive_curve (singlet_positive _) xs comm r,
    genuine_unimodular (singlet_volume _) X h r⟩,by positivity,?_⟩
  change lSq T*deriv (deriv (fun t=>potential (geodesic T X t))) 0/((X*X).trace/2)=_
  rw [t,(all_transverse_hessian (3*b) b X S h).deriv]
  have pol:lSq (squash (3*b) b)*transverseMass (3*b) b= -16/3:=
    relative_mass (Real.exp_ne_zero _) rfl
  rw [←pol,transverseMass];field_simp
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.genuine_fourteen
