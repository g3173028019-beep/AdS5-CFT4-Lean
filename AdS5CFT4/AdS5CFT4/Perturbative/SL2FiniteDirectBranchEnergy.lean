import AdS5CFT4.Perturbative.SL2FiniteDirectContinuation
import AdS5CFT4.Perturbative.SL2GeneralFiniteEnergy

/-! The true radical energy evaluated on a continuous actual branch
recovers its original one-loop anomalous dimension. This is a
limit of the full dispersion formula, not a formal Taylor model. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Filter Finset MagnonRep
open scoped Topology

def normalizedEnergy(z:ℝ×ℝ):ℝ:=16*Real.sin (momentum z.2/2)^2/(energy z.1 (momentum z.2)+1)

theorem normalizedEnergy_cont0(t:ℝ):ContinuousAt normalizedEnergy (0,t):=by
  have G:HasStrictFDerivAt (fun z:ℝ×ℝ=>z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0,t):=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
  have T:HasStrictFDerivAt (fun z:ℝ×ℝ=>z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,t):=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt
  obtain ⟨d,P⟩:=momentum_strict_jet T
  obtain ⟨ds,S⟩:=halfSin_strict_jet P
  have E:=energy_strict_zero G (show (0,t).1=0 by rfl) P
  have A:ContinuousAt (fun z:ℝ×ℝ=>16*Real.sin (momentum z.2/2)^2) (0,t):=
    ((S.pow 2).const_mul 16).continuousAt
  have B:ContinuousAt (fun z:ℝ×ℝ=>energy z.1 (momentum z.2)+1) (0,t):=E.continuousAt.add continuousAt_const
  unfold normalizedEnergy
  exact A.div B (by change energy 0 (momentum t)+1≠0; simp [energy])

theorem normalizedEnergy_zero(t:ℝ):normalizedEnergy (0,t)=2/(t^2+1/4):=by
  unfold normalizedEnergy
  simp only [energy,zero_pow (by decide:2≠0),mul_zero,zero_mul,add_zero,Real.sqrt_one]
  convert one_loop_energy_coord t using 1 <;>ring

theorem actual_same_branch_energy {n:ℕ}(b:ℝ→RootVector n)(C:ContinuousAt b 0):
    Tendsto (fun g=>energyShift g (b g)/g^2) (𝓝[≠] (0:ℝ))
      (𝓝 (∑i,2/((b 0 i)^2+1/4))) :=by
  let F(g:ℝ):ℝ:=∑i:Fin n,normalizedEnergy (g,b g i)
  have J(i:Fin n):ContinuousAt (fun g:ℝ=>normalizedEnergy (g,b g i)) 0:=by
    let f:=fun g:ℝ=>(g,b g i)
    have P:ContinuousAt f 0:=continuousAt_id.prodMk ((continuousAt_apply i (b 0)).comp C)
    have Q:ContinuousAt normalizedEnergy (f 0):=normalizedEnergy_cont0 (b 0 i)
    exact ContinuousAt.comp (g:=normalizedEnergy) (f:=f) Q P
  have A:ContinuousAt F 0:=tendsto_finsetSum univ fun i _=>(J i).tendsto
  have E:F 0=∑i,2/((b 0 i)^2+1/4):=by unfold F;simp only [normalizedEnergy_zero]
  have T:=A.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with g G
  have G0:g≠0:=G
  unfold F energyShift normalizedEnergy
  have U:(∑i:Fin n,(energy g (momentum (b g i))-1))/g^2=∑i:Fin n,(energy g (momentum (b g i))-1)/g^2:=by simp only [div_eq_mul_inv,sum_mul]
  rw [U]
  exact sum_congr rfl fun i _=>(true_energy_factor G0 _).symm

#print axioms actual_same_branch_energy
end AdS5CFT4.Perturbative.SL2.Finite
