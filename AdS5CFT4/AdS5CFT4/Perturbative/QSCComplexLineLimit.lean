import AdS5CFT4.Perturbative.QSCLineUniformPhysical
import AdS5CFT4.Perturbative.QSCUniformShiftLimit

/-! The actual physical mixed-Q matrix at a fixed
regular upper rapidity is an entire function of any
single finite complex Laurent perturbation at fixed
charges and leading amplitudes. The derivative of the
genuine finite-height algorithm converges locally
uniformly to the derivative of the physical solution.
No nonlinear gluing root or Jacobian invertibility is
assumed or inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter Set Metric
open scoped Matrix.Norms.Operator Topology

def ComplexLineSeeds.limit {T:LaurentLine}(S:ComplexLineSeeds T 16)(z u:ℂ):Mat4:=
  Filter.limUnder atTop (fun n=>ComplexLineSeeds.finite S z n u)

theorem ComplexLineSeeds.uniformDisk {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(b:ℝ):
    TendstoUniformlyOn (fun n u=>ComplexLineSeeds.finite S z n u)
      (ComplexLineSeeds.limit S z) atTop (closedBall 0 b):=by
  obtain ⟨Q,m,U⟩:=complexLine_disk_uniform T S b z Z
  exact uniform_subtype_lim (closedBall (0:ℂ) b) (fun n u=>ComplexLineSeeds.finite S z n u) Q m U

theorem ComplexLineSeeds.uniformEntryDisk {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(b:ℝ)(a j:Fin 4):
    TendstoUniformlyOn (fun n u=>ComplexLineSeeds.finite S z n u a j)
      (fun u=>ComplexLineSeeds.limit S z u a j) atTop (closedBall 0 b):=by
  have V:=ComplexLineSeeds.uniformDisk S z Z b
  rw [Metric.tendstoUniformlyOn_iff] at V ⊢
  intro ε ε0
  filter_upwards [V ε ε0] with n N u U
  have A:=N u U
  rw [dist_eq_norm] at A ⊢
  exact (Matrix.norm_apply_le_linfty_opNorm _ a j).trans_lt A

theorem ComplexLineSeeds.locallyUniformEntry {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(a j:Fin 4):
    TendstoLocallyUniformlyOn (fun n u=>ComplexLineSeeds.finite S z n u a j)
      (fun u=>ComplexLineSeeds.limit S z u a j) atTop Set.univ:=by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ KC
  obtain ⟨b,B⟩:=KC.isBounded.subset_closedBall (0:ℂ)
  exact (ComplexLineSeeds.uniformEntryDisk S z Z b a j).mono B

theorem ComplexLineSeeds.limitDiff {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(a j:Fin 4):
    Differentiable ℂ (fun u=>ComplexLineSeeds.limit S z u a j):=by
  rw [←differentiableOn_univ]
  exact (ComplexLineSeeds.locallyUniformEntry S z Z a j).differentiableOn
    (Eventually.of_forall (fun n=>(ComplexLineSeeds.finiteDiff S z Z n a j).differentiableOn)) isOpen_univ

theorem ComplexLineSeeds.limitDeriv {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(a j:Fin 4):
    TendstoLocallyUniformlyOn (fun n=>deriv (fun u=>ComplexLineSeeds.finite S z n u a j))
      (deriv (fun u=>ComplexLineSeeds.limit S z u a j)) atTop Set.univ:=
  (ComplexLineSeeds.locallyUniformEntry S z Z a j).deriv
    (Eventually.of_forall (fun n=>(ComplexLineSeeds.finiteDiff S z Z n a j).differentiableOn)) isOpen_univ

#print axioms ComplexLineSeeds.limitDiff
#print axioms ComplexLineSeeds.limitDeriv
end AdS5CFT4.Perturbative.QSC.MixedQ
