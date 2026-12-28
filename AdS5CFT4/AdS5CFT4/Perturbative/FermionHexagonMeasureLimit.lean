import AdS5CFT4.Perturbative.FermionHexagonResidue
import AdS5CFT4.Perturbative.FermionFiniteGRapidityGaudin

/-! Actual real-axis rapidity diagonal limit of the source fermion
hexagon. Use the previously constructed physical inverse map and
locally smooth full BES phase, rather than a formal Laurent symbol
or identification with the bosonic positive measure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep Set Filter
open scoped Topology

theorem fermionInvP_cont(g:ℝ):Continuous (invPlus g):=by
  have A:Continuous (amplitude g):=(amplitude_differentiable g).continuous
  have B:Continuous (fun p=>phase (-(p/2))):=by unfold phase;fun_prop
  change Continuous (fun p=>(amplitude g p:ℂ)*phase (-(p/2)))
  exact (Complex.continuous_ofReal.comp A).mul B

theorem fermionInvM_cont(g:ℝ):Continuous (invMinus g):=by
  have A:Continuous (amplitude g):=(amplitude_differentiable g).continuous
  have B:Continuous (fun p=>phase (p/2)):=by unfold phase;fun_prop
  change Continuous (fun p=>(amplitude g p:ℂ)*phase (p/2))
  exact (Complex.continuous_ofReal.comp A).mul B

theorem fermionRegular_diag_cont{g G p:ℝ}(H:|g|≤G)(P:p∈pairChart G):
    ContinuousAt (fermionRegular g p) p:=by
  have T:= (actual_joint_BES_derivative H (show (p,p)∈jointChart G from ⟨P,P⟩)).continuousAt
  have J:ContinuousAt (fun q:ℝ=>(p,q)) p:=(continuous_const.prodMk continuous_id).continuousAt
  have D:ContinuousAt (fun q=>theta g p q) p:=by
    simpa [Function.comp_def] using T.comp J
  have S:ContinuousAt (fun q=>phase (theta g p q)) p:=by
    have C:Continuous phase:=by unfold phase;fun_prop
    exact C.continuousAt.comp D
  have A:Continuous (fun q=>1-invMinus g p*invMinus g q):=
    continuous_const.sub (continuous_const.mul (fermionInvM_cont g))
  have B:Continuous (fun q=>1-invPlus g p*invPlus g q):=
    continuous_const.sub (continuous_const.mul (fermionInvP_cont g))
  have C:Continuous (fun q=>1-invMinus g q*invPlus g p):=
    continuous_const.sub ((fermionInvM_cont g).mul continuous_const)
  have E:Continuous (fun q=>(g:ℂ)*fermionEta g p*fermionEta g q):=
    continuous_const.mul (fermionEta_cont g)
  unfold fermionRegular
  exact ((((E.mul A).mul B).continuousAt.div C.continuousAt (inverse_product_ne g p p)).div
    S (Complex.exp_ne_zero _))

theorem actual_fermion_rapidity_measure_limit{g G p:ℝ}(G0:0<g)(H:|g|≤G)
    (P:p∈pairChart G)(S:Real.sin (p/2)≠0):
    Tendsto (fun v:ℝ=>I*((rapidity g p:ℂ)-v)*fermionPhysicalHex g p (pInverse g p S v))
      (𝓝[≠] (rapidity g p)) (𝓝 (fermionMeasure g p)):=by
  let u:=rapidity g p
  have A:Tendsto (pInverse g p S) (𝓝 u) (𝓝 p):=by
    have C:ContinuousAt (pInverse g p S) u:=(inverse_deriv g p S).continuousAt
    unfold ContinuousAt at C
    rw [show pInverse g p S u=p from inverse_point _ _ _] at C
    exact C
  have B:Tendsto (pInverse g p S) (𝓝[≠] u) (𝓝 p):=A.mono_left nhdsWithin_le_nhds
  have L:Tendsto (fun v=>fermionRegular g p (pInverse g p S v)) (𝓝[≠] u)
      (𝓝 (fermionRegular g p p)):=(fermionRegular_diag_cont H P).tendsto.comp B
  have D:Tendsto (fun v=>Real.sin (pInverse g p S v/2)) (𝓝[≠] u) (𝓝 (Real.sin (p/2))):=
    Real.continuous_sin.continuousAt.tendsto.comp (B.div_const 2)
  have E:∀ᶠ v in 𝓝[≠] u,Real.sin (pInverse g p S v/2)≠0:=
    D.eventually (isOpen_compl_singleton.mem_nhds (by simpa using S))
  have J:∀ᶠ v in 𝓝[≠] u,rapidity g (pInverse g p S v)=v:=
    (inverse_right g p S).filter_mono nhdsWithin_le_nhds
  have N:∀ᶠ v in 𝓝[≠] u,v∈({u}ᶜ:Set ℝ):=self_mem_nhdsWithin
  have C:(fun v:ℝ=>I*((rapidity g p:ℂ)-v)*fermionPhysicalHex g p (pInverse g p S v))
      =ᶠ[𝓝[≠] u] fun v=>I*fermionRegular g p (pInverse g p S v):=by
    filter_upwards [E,J,N] with v V K Q
    have U:rapidity g p≠rapidity g (pInverse g p S v):=by
      rw [K]
      exact (show v≠u from Q).symm
    have R:=regularized_fermion_pole G0 S V U
    rw [K] at R
    rw [mul_assoc,R]
  exact (tendsto_const_nhds.mul L).congr' C.symm

#print axioms actual_fermion_rapidity_measure_limit
end AdS5CFT4.Perturbative.BetheFiniteG
