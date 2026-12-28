import AdS5CFT4.Gauge.FuchsTaylorInverse
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
/-! Uniqueness of the actual analytic Fuchs germ for a fixed
seed. If a nonzero zero-seed difference has finite order n,
the first nonzero analytic factor is an eigenvector of the
residue with eigenvalue n≥1, contradicting nonresonance. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Complex Filter Set
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
theorem actual_fuchs_zero_germ{A:ℝ→End E}(C:ContinuousAt A 0)
    (N:∀n≥1,IsUnit (shift (A 0) n)){y dy:ℝ→E}(Y:AnalyticAt ℝ y 0)(Y0:y 0=0)
    {δ:ℝ}(dp:0<δ)(J:∀t∈Ioo 0 δ,HasDerivAt y (dy t) t∧t • dy t=A t (y t)):
    y=ᶠ[𝓝 (0:ℝ)] (fun _=>0):=by
  by_contra H
  have O:analyticOrderAt y 0≠⊤:=fun E=>H (analyticOrderAt_eq_top.mp E)
  let n:=analyticOrderNatAt y 0
  have X:analyticOrderAt y 0=(n:ℕ∞):=(Nat.cast_analyticOrderNatAt O).symm
  obtain ⟨g,G,G0,EQ⟩:=(Y.analyticOrderAt_eq_natCast).mp X
  have P:n≠0:=by
    intro Z
    have E:=EQ.self_of_nhds
    rw [Y0,sub_self,Z,pow_zero,one_smul] at E
    exact G0 E.symm
  have EQ0:y=ᶠ[𝓝 (0:ℝ)] (fun t=>t^n • g t):=by
    filter_upwards [EQ] with t E
    simpa only [sub_zero] using E
  have EG:∀ᶠ t in 𝓝[>] (0:ℝ),(n:ℝ) • g t+t • deriv g t=A t (g t):=by
    have E0:∀ᶠ t in 𝓝 (0:ℝ),y=ᶠ[𝓝 t] (fun t=>t^n • g t):=EQ0.eventually_nhds
    filter_upwards [Ioo_mem_nhdsGT dp,E0.filter_mono nhdsWithin_le_nhds,
      G.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with t ht HE HG
    have T:=J t ht
    have Dg:HasDerivAt g (deriv g t) t:=HG.differentiableAt.hasDerivAt
    have D:HasDerivAt y (((n:ℝ)*t^(n-1)) • g t+t^n • deriv g t) t:=
      (((hasDerivAt_pow n t).smul Dg).congr_of_eventuallyEq HE).congr_deriv (add_comm _ _)
    have V:=D.unique T.1
    have TT:=T.2
    rw [←V,HE.self_of_nhds] at TT
    have R:t^n≠0:=pow_ne_zero _ ht.1.ne'
    have S:t^n=t*t^(n-1):=by rw [←pow_succ'];congr 1;omega
    have LHS:t • (((n:ℝ)*t^(n-1)) • g t+t^n • deriv g t)=t^n • ((n:ℝ) • g t+t • deriv g t):=by
      simp only [smul_add,smul_smul]
      rw [S]
      congr 1 <;>try (congr 1) <;>ring
    have RHS:A t (t^n • g t)=t^n • A t (g t):=((A t).restrictScalars ℝ).map_smul _ _
    rw [LHS,RHS] at TT
    have F:=congrArg (fun z:E=>(t^n)⁻¹ • z) TT
    simpa only [smul_smul,inv_mul_cancel₀ R,one_smul] using F
  have L:Tendsto (fun t=>(n:ℝ) • g t+t • deriv g t) (𝓝[>] (0:ℝ)) (𝓝 ((n:ℝ) • g 0)):=by
    have Dg:Tendsto (deriv g) (𝓝[>] (0:ℝ)) (𝓝 (deriv g 0)):=G.deriv.continuousAt.continuousWithinAt.tendsto
    have Gt:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)):=G.continuousAt.continuousWithinAt.tendsto
    have It:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=continuousAt_id.continuousWithinAt.tendsto
    simpa only [zero_smul,add_zero] using ((tendsto_const_nhds (x:=(n:ℝ))).smul Gt).add (It.smul Dg)
  have R:Tendsto (fun t=>A t (g t)) (𝓝[>] (0:ℝ)) (𝓝 (A 0 (g 0))):=
    (C.clm_apply G.continuousAt).continuousWithinAt.tendsto
  have EQlim:=tendsto_nhds_unique_of_eventuallyEq L R EG
  have V:shift (A 0) n (g 0)=0:=by
    change (n:ℂ) • g 0-A 0 (g 0)=0
    rw [←EQlim,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    push_cast
    exact sub_self _
  have U:=N n (by omega)
  have Z:=Ring.inverse_mul_cancel (shift (A 0) n) U
  have E2:=congrArg (fun F:End E=>F (g 0)) Z
  change Ring.inverse (shift (A 0) n) (shift (A 0) n (g 0))=g 0 at E2
  rw [V,map_zero] at E2
  exact G0 E2.symm
#print axioms actual_fuchs_zero_germ
end AdS5CFT4.Gauge.FuchsTaylor
