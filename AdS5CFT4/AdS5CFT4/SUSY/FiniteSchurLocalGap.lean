import AdS5CFT4.SUSY.FiniteSchurContinuousState
import Mathlib.Topology.Compactness.Compact
/-! A single actual complementary spectral gap at the seed point
persists locally. Uniform nonvanishing of the actual reduced
determinant on a compact energy window follows from continuity;
no continuity of individually labeled complementary eigenvalues
or eigenvectors is assumed. -/
noncomputable section
open BigOperators Matrix Filter Set
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]
variable {X:Type*}[TopologicalSpace X]

lemma actual_resolvent_det_zero(H:HMat I)(h:H.IsHermitian)(i:I):
    (resolvent H (compE H h i)).det=0:=by
  let U:=compU H h
  let A:=resolvent H (compE H h i)
  have W:star U*U=1:=Unitary.coe_star_mul_self (comp_hermitian h).eigenvectorUnitary
  have Wd:(star U).det*U.det=1:=by rw [←Matrix.det_mul,W,Matrix.det_one]
  have Q:(star U*A*U).det=0:=by
    change (star (compU H h)*resolvent H (compE H h i)*compU H h).det=0
    rw [rotated_resolvent,Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm (star U).det A.det,mul_assoc,Wd,mul_one] at Q
  exact Q

theorem actual_local_gap(H:X→HMat I)(hH:∀t,(H t).IsHermitian)(t₀:X)(g:ℝ)(hg:0<g)
    (G:∀i,2*g≤|seedEnergy (H t₀)-compE (H t₀) (hH t₀) i|)
    (cont:∀i j,Continuous (fun t=>H t i j)):
    ∀ᶠ t in 𝓝 t₀,∀i,g≤|seedEnergy (H t)-compE (H t) (hH t) i|:=by
  have A:Continuous (fun t=>seedEnergy (H t)):=Complex.continuous_re.comp (cont none none)
  let F:X×ℝ→ℂ:=fun p=>(resolvent (H p.1) (seedEnergy (H p.1)+p.2)).det
  have cF:Continuous F:=by
    exact (continuous_resolvent (fun p:X×ℝ=>H p.1) (fun p=>seedEnergy (H p.1)+p.2)
      (fun i j=>(cont i j).comp continuous_fst)
      ((A.comp continuous_fst).add continuous_snd)).matrix_det
  have K(y:ℝ)(hy:y∈Icc (-g) g):F (t₀,y)≠0:=by
    apply actual_resolvent_det (H t₀) (hH t₀) (seedEnergy (H t₀)+y)
    intro i E
    have J:=G i
    rw [←E] at J
    have B:|seedEnergy (H t₀)-(seedEnergy (H t₀)+y)|≤g:=by
      apply abs_le.mpr
      exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
    linarith
  have Y:∀ᶠ t in 𝓝 t₀,∀y∈Icc (-g) g,F (t,y)≠0:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    exact cF.continuousAt.tendsto.eventually_ne (K y hy)
  filter_upwards [Y] with t ht i
  by_contra J
  have JJ:|compE (H t) (hH t) i-seedEnergy (H t)|<g:=by
    rw [abs_sub_comm]
    exact lt_of_not_ge J
  have B:compE (H t) (hH t) i-seedEnergy (H t)∈Icc (-g) g:=abs_le.mp JJ.le
  have E:=ht _ B
  change (resolvent (H t) (seedEnergy (H t)+(compE (H t) (hH t) i-seedEnergy (H t)))).det≠0 at E
  rw [show seedEnergy (H t)+(compE (H t) (hH t) i-seedEnergy (H t))=compE (H t) (hH t) i by ring,
    actual_resolvent_det_zero] at E
  exact E rfl

#print axioms actual_resolvent_det_zero
#print axioms actual_local_gap
end AdS5CFT4.SUSY.FiniteSchur
