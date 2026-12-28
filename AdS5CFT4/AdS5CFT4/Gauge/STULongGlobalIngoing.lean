import AdS5CFT4.Gauge.STULongFullExterior
import AdS5CFT4.Gauge.STULongFuchsIngoing
/-! Actual original ingoing analytic modes continued to every
finite exterior radius. Match on a common punctured horizon
band by physical IVP uniqueness, not by a guessed transfer
matrix or a normalizable boundary condition. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem actual_global_horizon_mode{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:Fin 6→ℂ):
    ∃y u:ℝ→State15,AnalyticAt ℝ y 0∧y 0=physicalSeed Q h s (k:ℂ) a∧
      (∀ r:ℝ, h < r →HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r)∧
      ∃δ>0,EqOn u (frobState Q h s y) (Ioo h (h+δ)):=by
  obtain ⟨y,H,V,δ,dp,J⟩:=actual_frob_horizon_state hp qp temp hs hk a
  let f:=frobState Q h s y
  let r0:=h+δ/2
  have R0:r0∈Ioo h (h+δ):=⟨by dsimp [r0];linarith,by dsimp [r0];linarith⟩
  obtain ⟨u,U,D⟩:=actual_full_exterior_evolution hp R0.1 qp temp hs.ne' hk (f r0)
  refine ⟨y,u,H,V,D,δ,dp,?_⟩
  intro r R
  let l:ℝ:=(h+min r0 r)/2
  let b:ℝ:=(h+δ+max r0 r)/2
  have m:h<min r0 r:=lt_min R0.1 R.1
  have M:max r0 r<h+δ:=max_lt R0.2 R.2
  have ml:h<l:=by unfold l;linarith
  have mb:b<h+δ:=by unfold b;linarith
  have rI:r∈Ioo l b:=⟨by unfold l;linarith [min_le_right r0 r],by unfold b;linarith [le_max_right r0 r,R.2]⟩
  have r0I:r0∈Ioo l b:=⟨by unfold l;linarith [min_le_left r0 r],by unfold b;linarith [le_max_left r0 r,R0.2]⟩
  exact actual_compact_unique hp ml qp temp s k hk hs.ne' r0I u f
    (fun t ht=>D t (ml.trans ht.1)) (fun t ht=>J t ⟨ml.trans ht.1,ht.2.trans mb⟩) U rI
theorem actual_global_profile_rows{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (u:ℝ→State15)(J:∀ r:ℝ, h < r →HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r):
    let P:=reconstructedProfile Q h qp s (k:ℂ) u
    PhysicalProfile P Q h∧profileState P=u∧∀ r:ℝ, h < r →consAt P Q h r∧actualScalarCondition P r∧actualAxionCondition P r:=by
  dsimp only
  let P:=reconstructedProfile Q h qp s (k:ℂ) u
  have E:PhysicalProfile P Q h:=reconstructed_physical hp qp temp _ _ u
  have S:profileState P=u:=reconstructed_state Q h qp _ _ u
  refine ⟨E,S,?_⟩
  intro r hr
  have R:r∈Ioo h (r+1):=⟨hr,by linarith⟩
  have T(t:ℝ)(ht:t∈Ioo h (r+1)):GenuineAt P t:=
    reconstructed_complex_genuine hp ht.1 qp temp s k hk hs.ne' u ht (fun x hx=>J x hx.1)
  have N:∀ᶠ t in 𝓝 r,GenuineAt P t:=by
    filter_upwards [isOpen_Ioo.mem_nhds R] with t ht
    exact T t ht
  have ND:conDet (P.M r) (physicalBGJet Q (horizonM Q h) r) P.s (Complex.I*P.k)≠0:=by
    change conDet (safeBase Q (horizonM Q h) qp r) (physicalBGJet Q (horizonM Q h) r) s (Complex.I*(k:ℂ))≠0
    rw [actual_safe_base Q _ r qp (hp.trans hr) (physical_ap hp hr qp temp)]
    exact physical_complex_det hp hr qp temp s k hk hs.ne'
  apply (state_equivalence E hr hp qp (T r R) N ND).mpr
  rw [S,show stateOp P Q h r=physSlope Q h qp s (k:ℂ) (r,u r) from reconstructed_op hp hr qp temp _ _ u]
  exact J r hr
#print axioms actual_global_horizon_mode
#print axioms actual_global_profile_rows
end AdS5CFT4.Gauge.STULongDual
