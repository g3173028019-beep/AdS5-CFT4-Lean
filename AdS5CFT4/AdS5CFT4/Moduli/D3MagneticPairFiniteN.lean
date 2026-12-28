import AdS5CFT4.Moduli.D3MagneticPairPhysical
/-! Linearized pairwise massless exchange for a finite set of
separated color branes with one magnetic Cartan value each.
The unoriented pairs are precisely the previous complex
W-root variables. Superposition at linearized tree order
does not include nonlinear backreaction or many-body terms. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair
open Real Set Filter Finset MultiPhoton StaticForce Schwinger
open scoped Topology BigOperators

def gravityMulti {N:ℕ}(gs α:ℝ)(x:Positions N)(B:Fin N→ℝ)(t:ℝ):ℝ:=
    ∑r:RootPair N,physicalPair gs α (mRoot x r) (B r.1.1) (B r.1.2) t

private theorem finite_limit {ι:Type*}(s:Finset ι)(f:ι→ℝ→ℝ)(L:ι→ℝ)
    (H:∀i∈s,Tendsto (f i) (𝓝[≠](0:ℝ)) (𝓝 (L i))):
    Tendsto (fun t:ℝ=>∑i∈s,f i t) (𝓝[≠]0) (𝓝 (∑i∈s,L i)):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s h ih=>
    simp only [sum_insert h]
    exact (H i (mem_insert_self _ _)).add (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem actual_finite_gravity_quartic {N:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (x:Positions N)(B:Fin N→ℝ)(sep:∀r:RootPair N,displacement x r.1.1 r.1.2≠0):
    Tendsto (fun t=>gravityMulti gs α x B t/t^4) (𝓝[≠] 0)
      (𝓝 (∑r:RootPair N,(bRoot B r)^4/(16*π^2*(mRoot x r)^4))):=by
  have H(r:RootPair N):0<mRoot x r:=sqrt_pos.mpr (mass_pos (sep r))
  have T:=finite_limit (univ:Finset (RootPair N))
    (fun r t=>physicalPair gs α (mRoot x r) (B r.1.1) (B r.1.2) t/t^4)
    (fun r=>(bRoot B r)^4/(16*π^2*(mRoot x r)^4))
    (fun r _=>absolute_pair_quartic gp ap (H r) (B r.1.1) (B r.1.2))
  simpa [gravityMulti,sum_div] using T

theorem actual_finite_W_gravity_agreement {N:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (x:Positions N)(B:Fin N→ℝ)(sep:∀r:RootPair N,displacement x r.1.1 r.1.2≠0):
    Tendsto (fun t=>(gravityMulti gs α x B t-multiroot x B t)/t^4) (𝓝[≠] 0) (𝓝 0):=by
  have H:=(actual_finite_gravity_quartic gp ap x B sep).sub (finite_multiroot_quartic x B sep)
  simp only [sub_self] at H
  simpa only [sub_div] using H

theorem physical_pair_nonnegative {gs α M:ℝ}(gp:0<gs)(ap:0<α)(Mp:0<M)(A B t:ℝ):
    0≤physicalPair gs α M A B t:=by
  unfold physicalPair interactionL
  rw [absolute_D3_exchange_normal gp ap]
  exact mul_nonneg (by unfold Green6;positivity) (attraction_nonnegative _ _)

theorem physical_pair_zero_iff {gs α M:ℝ}(gp:0<gs)(ap:0<α)(Mp:0<M)(A B t:ℝ)(tn:t≠0):
    physicalPair gs α M A B t=0 ↔ A=B:=by
  unfold physicalPair interactionL
  rw [absolute_D3_exchange_normal gp ap]
  have h:0<π*Green6 (2*π*α*M):=by unfold Green6;positivity
  rw [mul_eq_zero,or_iff_right h.ne',no_force_iff]
  exact ⟨fun eq=>mul_left_cancel₀ (mul_ne_zero tn (by positivity:2*π*α≠0)) (by simpa [mul_assoc] using eq),
    fun e=>by rw [e]⟩

theorem actual_common_flux_no_force {N:ℕ}{gs α t:ℝ}(gp:0<gs)(ap:0<α)(tn:t≠0)
    (x:Positions N)(B:Fin N→ℝ)(sep:∀r:RootPair N,displacement x r.1.1 r.1.2≠0):
    gravityMulti gs α x B t=0 ↔ ∀a b,B a=B b:=by
  have H(r:RootPair N):0<mRoot x r:=sqrt_pos.mpr (mass_pos (sep r))
  unfold gravityMulti
  rw [sum_eq_zero_iff_of_nonneg (fun r _=>physical_pair_nonnegative gp ap (H r) _ _ _)]
  constructor
  · intro P a b
    rcases lt_trichotomy a b with h|h|h
    · exact (physical_pair_zero_iff gp ap (H ⟨(a,b),h⟩) _ _ t tn).mp (P _ (mem_univ _))
    · rw [h]
    · exact ((physical_pair_zero_iff gp ap (H ⟨(b,a),h⟩) _ _ t tn).mp (P _ (mem_univ _))).symm
  · intro E r hr
    exact (physical_pair_zero_iff gp ap (H r) _ _ t tn).mpr (E _ _)

#print axioms actual_finite_gravity_quartic
#print axioms actual_finite_W_gravity_agreement
#print axioms actual_common_flux_no_force
end AdS5CFT4.Moduli.MagneticPair
