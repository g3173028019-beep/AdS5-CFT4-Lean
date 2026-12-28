import AdS5CFT4.Perturbative.QSCParameterUniformBounds
import AdS5CFT4.Perturbative.QSCKonishiHighExistence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Joint continuity in the genuine physical rapidity
and all compact trial parameters of the actual
power-renormalized seed, P and P^a. Same charge-dependent
complex powers as the unnormalized QSC recurrence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric
open scoped Matrix.Norms.Operator

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def paramHigh(E:Type*)(ρ:ℝ):Set (E × ℂ):=Set.univ ×ˢ {z:ℂ|High ρ z}

theorem paramHigh_slit (ρ:ℝ)(q:E × ℂ)(Q:q∈paramHigh E ρ):q.2∈slitPlane:=by
  rw [mem_slitPlane_iff]
  exact Or.inr (by linarith [Q.2.1])

theorem paramHigh_recip_cont (ρ:ℝ):
    ContinuousOn (fun q:E × ℂ => q.2⁻¹) (paramHigh E ρ):=by
  have C:ContinuousOn (fun q:E × ℂ => q.2) (paramHigh E ρ):=continuous_snd.continuousOn
  exact C.inv₀ (fun q Q => high_nonzero _ _ Q.2)

theorem paramHigh_recip_map (ρ R:ℝ)(ρ0:0<ρ)(S:ρ≤R):
    MapsTo (fun q:E × ℂ => (q.1,q.2⁻¹)) (paramHigh E ρ) (paramDisk E R):=by
  intro q Q
  exact ⟨Set.mem_univ _,by
    rw [mem_closedBall,dist_eq_norm,sub_zero]
    exact (high_reciprocal ρ ρ0 q.2 Q.2).le.trans S⟩

theorem paramHigh_up_map (ρ:ℝ)(t:ℝ)(T:0≤t):
    MapsTo (fun q:E × ℂ => (q.1,q.2+(t:ℂ)*I)) (paramHigh E ρ) (paramHigh E ρ):=
  fun q Q => ⟨Set.mem_univ _,high_up ρ q.2 Q.2 t T⟩

theorem paramUp_continuous (t:ℝ):
    Continuous (fun q:E × ℂ => (q.1,q.2+(t:ℂ)*I)):=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

theorem param_full_continuous {X:KinParameterData E}{k:ℕ}(S:FamilyMatrixSeed X k)(ρ:ℝ):
    ContinuousOn (fun q:E × ℂ => (S.at q.1).full q.2) (paramHigh E ρ):=by
  let K:=paramHigh E ρ
  let v:E × ℂ → E × ℂ:=fun q => (q.1,q.2⁻¹)
  have V:ContinuousOn v K:=continuous_fst.continuousOn.prodMk (paramHigh_recip_cont ρ)
  have B:ContinuousOn (fun q:E × ℂ => (S.at q.1).matrix q.2⁻¹) K:=S.matrixCont.comp_continuousOn V
  apply continuousOn_pi.mpr
  intro a
  apply continuousOn_pi.mpr
  intro i
  have H:ContinuousOn (fun q:E × ℂ => kinH (X.dim q.1) i-kinM a) K:=
    ((X.hCont i).comp continuous_fst).sub continuous_const |>.continuousOn
  have C:ContinuousOn (fun q:E × ℂ => q.2^(kinH (X.dim q.1) i-kinM a)) K:=
    continuous_snd.continuousOn.cpow H (paramHigh_slit ρ)
  have D:ContinuousOn (fun q:E × ℂ => (S.at q.1).matrix q.2⁻¹ a i) K:=
    (continuousOn_pi.mp (continuousOn_pi.mp B a) i)
  apply (C.mul D).congr
  intro q Q
  exact (S.at q.1).full_entry q.2 (high_nonzero ρ _ Q.2) a i

theorem param_physP_continuous (X:KinParameterData E)(ρ:ℝ)(ρ0:0<ρ)(R:ρ≤X.radius):
    ContinuousOn (fun q:E × ℂ => physicalPChart (X.p q.1) q.2) (paramHigh E ρ):=by
  let K:=paramHigh E ρ
  let v:E × ℂ → E × ℂ:=fun q => (q.1,q.2⁻¹)
  have V:ContinuousOn v K:=continuous_fst.continuousOn.prodMk (paramHigh_recip_cont ρ)
  apply continuousOn_pi.mpr
  intro a
  have P:ContinuousOn (fun q:E × ℂ => X.p q.1 q.2⁻¹ a) K:=
    (X.pCont a).comp V (paramHigh_recip_map ρ X.radius ρ0 R)
  have C:ContinuousOn (fun q:E × ℂ => q.2^(-kinM a)) K:=
    continuous_snd.continuousOn.cpow continuousOn_const (paramHigh_slit ρ)
  exact C.mul P

theorem param_physR_continuous (X:KinParameterData E)(ρ:ℝ)(ρ0:0<ρ)(R:ρ≤X.radius):
    ContinuousOn (fun q:E × ℂ => physicalRChart (X.r q.1) q.2) (paramHigh E ρ):=by
  let K:=paramHigh E ρ
  let v:E × ℂ → E × ℂ:=fun q => (q.1,q.2⁻¹)
  have V:ContinuousOn v K:=continuous_fst.continuousOn.prodMk (paramHigh_recip_cont ρ)
  apply continuousOn_pi.mpr
  intro a
  have P:ContinuousOn (fun q:E × ℂ => X.r q.1 q.2⁻¹ a) K:=
    (X.rCont a).comp V (paramHigh_recip_map ρ X.radius ρ0 R)
  have C:ContinuousOn (fun q:E × ℂ => q.2^(kinM a-1)) K:=
    continuous_snd.continuousOn.cpow continuousOn_const (paramHigh_slit ρ)
  exact C.mul P

#print axioms param_full_continuous
#print axioms param_physP_continuous
#print axioms param_physR_continuous
end AdS5CFT4.Perturbative.QSC.MixedQ
