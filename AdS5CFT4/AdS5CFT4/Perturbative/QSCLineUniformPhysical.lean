import AdS5CFT4.Perturbative.QSCComplexLineCompactSeed
import AdS5CFT4.Perturbative.QSCLineFiniteTransport
import AdS5CFT4.Perturbative.QSCParameterFiniteTransferUniform

/-! On every compact complex source-parameter disk
the actual finite-height physical mixed transfer
has a uniform limit, using the same genuine order-16
polynomial-parameter seed. No independent pointwise
selection of finite limits is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Metric Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem complexLine_disk_uniform (T:LaurentLine)(S:ComplexLineSeeds T 16)
    (b:ℝ)(z:ℂ)(Z:0<z.im):
    ∃(Q:closedBall (0:ℂ) b→Mat4)(m:ℕ),
      TendstoUniformly (fun n (x:closedBall (0:ℂ) b)=>ComplexLineSeeds.finite S z (m+n) x) Q atTop:=by
  let E:=closedBall (0:ℂ) b
  let A0:=T.family b
  obtain ⟨ρ,ρ0,ρ1,Safe⟩:=chart_safe_uniform A0.g A0.gCont A0.gPos
  let X:=A0.data ρ ρ0 ρ1 Safe
  let A:=A0.upperData ρ ρ0 ρ1 Safe
  let F:FamilyMatrixSeed X 16:=lineRestrict S b ρ ρ0 ρ1 Safe
  obtain ⟨B⟩:=family_seed_uniform_bounds F
  let H:=max A.height (max 1 B.radius⁻¹)
  have high(z:ℂ)(Z:Above H z):High B.radius z:=
    ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt Z,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt Z⟩
  have asym(z:ℂ)(Z:Above H z):Above A.height z:=(le_max_left _ _).trans_lt Z
  have half(z:ℂ)(Z:Above H z):Above H (z+I/2):=by
    unfold Above at *
    simp [Complex.add_im,Complex.div_im]
    linarith
  have D(x:E)(w:ℂ)(W:Above H w):(F.at x).highQ w=zTransfer (A.P x) (A.R x) w*(F.at x).highQ (w+I):=by
    rw [zTransfer,A.chartP _ _ (asym _ (half _ W)),A.chartR _ _ (asym _ (half _ W))]
    have HH:High (B.allBounds x).radius w:=by rw [B.radiusEq];exact high _ W
    exact high_actual_transport _ (B.allBounds x) (X.dimLow x) (X.dimHigh x) (A.nullReduced x) w HH
  let K:Set (E × ℂ):=Set.univ ×ˢ {z}
  have KC:IsCompact K:=isCompact_univ.prod isCompact_singleton
  have KU:K⊆paramUpper E:=by
    intro q Q
    have E0:q.2=z:=mem_singleton_iff.mp Q.2
    exact ⟨mem_univ _,by rw [E0];exact Z⟩
  obtain ⟨m,M⟩:=exists_nat_gt (H-z.im)
  have M0:∀q∈K,Above H (rising q.2 m):=by
    intro q Q
    have E0:q.2=z:=mem_singleton_iff.mp Q.2
    unfold Above
    rw [E0,rising_im]
    linarith
  refine ⟨fun x=>extendUpper (A.P x) (A.R x) (F.at x).highQ H z,m,?_⟩
  have U:=actual_upper_finite_uniform A F B H high asym D K KC KU m M0
  rw [Metric.tendstoUniformlyOn_iff] at U
  rw [Metric.tendstoUniformly_iff]
  intro ε E0
  filter_upwards [U ε E0] with n N x
  exact N (x,z) ⟨mem_univ _,mem_singleton z⟩

#print axioms complexLine_disk_uniform
end AdS5CFT4.Perturbative.QSC.MixedQ
