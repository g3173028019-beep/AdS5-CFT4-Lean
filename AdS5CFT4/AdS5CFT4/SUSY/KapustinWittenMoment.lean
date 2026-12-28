import AdS5CFT4.SUSY.KapustinWittenFields

/-! Actual gauge-covariant divergence is the local real moment-map
constraint. Its integration-by-parts identity retains the divergence
term; only appropriate boundary decay would make the integrated
Hamiltonian moment map follow. Gauge covariance uses the already
proved *position-dependent* matrix frame change. -/
noncomputable section
namespace AdS5CFT4.SUSY.KapustinWitten
open AdS5CFT4.Gauge
variable {N:ℕ}
lemma traceCovRule (A:One N)(i:Ix)(X Y:M N):
 continuum.partialD i (pair X Y)=
 pair (cov continuum A i X) Y+pair X (cov continuum A i Y):=by
 exact trace_product_rule continuum (pack A (fun _=>0)) (.inl i) X Y

theorem moment_duality (A Φ:One N)(u:M N):
 (∑ i:Ix,pair (cov continuum A i u) (Φ i))=
 (∑ i:Ix,continuum.partialD i (pair u (Φ i)))+pair u (moment A Φ):=by
 calc
  _=∑ i:Ix,(continuum.partialD i (pair u (Φ i))-pair u (cov continuum A i (Φ i))):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [traceCovRule,add_sub_cancel_right]
  _=_:=by
    simp [moment,pair,Finset.sum_add_distrib,Finset.mul_sum,Matrix.trace_sum,sub_eq_add_neg]

theorem moment_covariance (A Φ:One N)(g:(M N)ˣ):
 moment (changeFrame continuum g A) (fun i=>conjugate g (Φ i))=
 conjugate g (moment A Φ):=by
 unfold moment
 simp_rw [cov_change]
 simp [conjugate,Finset.mul_sum,Finset.sum_mul]

theorem real_covariance (A Φ:One N)(g:(M N)ˣ)(i j:Ix):
 realCurv (changeFrame continuum g A) (fun i=>conjugate g (Φ i)) i j=
 conjugate g (realCurv A Φ i j):=by
 unfold realCurv
 rw [curvature_change,←conjugate_bracket]
 simp [conjugate,sub_mul,mul_sub]

theorem mixed_covariance (A Φ:One N)(g:(M N)ˣ)(i j:Ix):
 mixedCurv (changeFrame continuum g A) (fun i=>conjugate g (Φ i)) i j=
 conjugate g (mixedCurv A Φ i j):=by
 unfold mixedCurv
 rw [cov_change,cov_change]
 simp [conjugate,sub_mul,mul_sub]

theorem complex_branch_gauge (A Φ:One N)(hA:compact A)(hΦ:compact Φ)
 (g:(M N)ˣ)(hAg:compact (changeFrame continuum g A))
 (hΦg:compact (fun i=>conjugate g (Φ i))):
 equation Complex.I A Φ→equation Complex.I (changeFrame continuum g A) (fun i=>conjugate g (Φ i)):=by
 rw [complexified_real_system A Φ hA hΦ,complexified_real_system _ _ hAg hΦg]
 rintro ⟨h,m⟩
 refine ⟨fun i j=>⟨?_,?_⟩,?_⟩
 · rw [real_covariance,(h i j).1];simp [conjugate]
 · rw [mixed_covariance,(h i j).2];simp [conjugate]
 · rw [moment_covariance,m];simp [conjugate]
#print axioms moment_duality
#print axioms complex_branch_gauge
end AdS5CFT4.SUSY.KapustinWitten
