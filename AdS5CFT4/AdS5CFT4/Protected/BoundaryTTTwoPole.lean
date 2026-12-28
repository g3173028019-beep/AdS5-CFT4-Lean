import AdS5CFT4.Protected.BoundaryTTPole

/-! Below the real threshold, actual existence and uniqueness
of the two positive Euclidean TT roots. No numeric plotting
or assumed Lambert W branches. Genuine logarithmic IR limit,
strict monotonicity on the two sides, and intermediate value.
This counts roots of the quadratic kernel only, not a global
unitarity or UV-completion statement. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryTT
open Real Set Filter
open scoped Topology
lemma actual_pole_IR(ρ C Λ:ℝ)(hΛ:0<Λ):Tendsto (poleKernel ρ C Λ) (𝓝[>] 0) (𝓝 ρ):=by
  have H:Tendsto (fun q:ℝ=>log q*q^2) (𝓝[>] 0) (𝓝 0):=by
    simpa [Real.rpow_two] using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<2 by norm_num)
  have Z:Tendsto (fun q:ℝ=>q^2) (𝓝[>] 0) (𝓝 0):=by
    have J:Tendsto (fun q:ℝ=>q^2) (𝓝 0) (𝓝 0):=by simpa using (tendsto_id : Tendsto (fun q:ℝ=>q) (𝓝 0) (𝓝 0)).pow 2
    exact J.mono_left nhdsWithin_le_nhds
  have J:=((H.sub (Z.mul_const (log Λ))).const_mul C).const_add ρ
  have K:Tendsto (fun q:ℝ=>ρ+C*(log q*q^2-q^2*log Λ)) (𝓝[>] 0) (𝓝 ρ):=by simpa using J
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
  have Q:0<q:=hq
  unfold poleKernel;rw [log_div Q.ne' hΛ.ne'];ring

lemma left_positive(ρ C Λ:ℝ)(hρ:0<ρ)(hΛ:0<Λ):∃q:ℝ,0<q ∧ q<criticalMomentum Λ ∧ 0<poleKernel ρ C Λ q:=by
  have H:∀ᶠ q:ℝ in 𝓝[>] 0,poleKernel ρ C Λ q∈Ioi (0:ℝ):=(actual_pole_IR ρ C Λ hΛ).eventually (Ioi_mem_nhds hρ)
  have J:∀ᶠ q:ℝ in 𝓝[>] 0,q∈Ioo (0:ℝ) (criticalMomentum Λ):=Ioo_mem_nhdsGT (critical_pos hΛ)
  obtain ⟨q,hq,hf⟩:=(J.and H).exists
  exact ⟨q,hq.1,hq.2,hf⟩

lemma left_root(ρ C Λ:ℝ)(hρ:0<ρ)(hC:0<C)(hΛ:0<Λ)(hSub:ρ<criticalInverse C Λ):
    ∃q:ℝ,0<q ∧ q<criticalMomentum Λ ∧ poleKernel ρ C Λ q=0:=by
  obtain ⟨s,hs,hsc,hk⟩:=left_positive ρ C Λ hρ hΛ
  have M:poleKernel ρ C Λ (criticalMomentum Λ)<0:=by rw [actual_critical_value ρ C hΛ];linarith
  have cont:ContinuousOn (poleKernel ρ C Λ) (Icc s (criticalMomentum Λ)):=(pole_cont ρ C Λ hΛ).mono (fun t ht=>lt_of_lt_of_le hs ht.1)
  obtain ⟨q,hq,hQ⟩:=intermediate_value_Icc' hsc.le cont (show (0:ℝ)∈Icc (poleKernel ρ C Λ (criticalMomentum Λ)) (poleKernel ρ C Λ s) from ⟨M.le,hk.le⟩)
  have T:q<criticalMomentum Λ:=lt_of_le_of_ne hq.2 (by intro E;rw [E] at hQ;linarith)
  exact ⟨q,lt_of_lt_of_le hs hq.1,T,hQ⟩
lemma right_root(ρ C Λ:ℝ)(hρ:0<ρ)(hC:0<C)(hΛ:0<Λ)(hSub:ρ<criticalInverse C Λ):
    ∃q:ℝ,criticalMomentum Λ<q ∧ q<Λ ∧ poleKernel ρ C Λ q=0:=by
  have M:poleKernel ρ C Λ (criticalMomentum Λ)<0:=by rw [actual_critical_value ρ C hΛ];linarith
  have N:poleKernel ρ C Λ Λ=ρ:=by unfold poleKernel;rw [div_self hΛ.ne',log_one,mul_zero,add_zero]
  have cont:ContinuousOn (poleKernel ρ C Λ) (Icc (criticalMomentum Λ) Λ):=(pole_cont ρ C Λ hΛ).mono (fun t ht=>lt_of_lt_of_le (critical_pos hΛ) ht.1)
  obtain ⟨q,hq,hQ⟩:=intermediate_value_Icc (critical_lt hΛ).le cont (show (0:ℝ)∈Icc (poleKernel ρ C Λ (criticalMomentum Λ)) (poleKernel ρ C Λ Λ) from ⟨M.le,by rw [N];exact hρ.le⟩)
  have P:criticalMomentum Λ<q:=lt_of_le_of_ne hq.1 (by intro E;rw [←E] at hQ;linarith)
  have Q:q<Λ:=lt_of_le_of_ne hq.2 (by intro E;rw [E,N] at hQ;linarith)
  exact ⟨q,P,Q,hQ⟩

theorem actual_two_positive_poles(ρ C Λ:ℝ)(hρ:0<ρ)(hC:0<C)(hΛ:0<Λ)(hSub:ρ<criticalInverse C Λ):
    ∃l r:ℝ,0<l ∧ l<criticalMomentum Λ ∧ criticalMomentum Λ<r ∧ r<Λ ∧
      poleKernel ρ C Λ l=0 ∧ poleKernel ρ C Λ r=0 ∧
      ∀q:ℝ,0<q→(poleKernel ρ C Λ q=0↔q=l∨q=r):=by
  obtain ⟨l,hl,hL,hl0⟩:=left_root ρ C Λ hρ hC hΛ hSub
  obtain ⟨r,hR,hr,hr0⟩:=right_root ρ C Λ hρ hC hΛ hSub
  refine ⟨l,r,hl,hL,hR,hr,hl0,hr0,?_⟩
  intro q hq;constructor
  · intro Q
    rcases lt_trichotomy q (criticalMomentum Λ) with h|h|h
    · exact Or.inl ((pole_below_strict ρ C Λ hC hΛ).injOn ⟨hq,h.le⟩ ⟨hl,hL.le⟩ (Q.trans hl0.symm))
    · rw [h,actual_critical_value ρ C hΛ] at Q;linarith
    · exact Or.inr ((pole_above_strict ρ C Λ hC hΛ).injOn (show q∈Ici (criticalMomentum Λ) from h.le) (show r∈Ici (criticalMomentum Λ) from hR.le) (Q.trans hr0.symm))
  · rintro (rfl|rfl);exact hl0;exact hr0
#print axioms actual_pole_IR
#print axioms actual_two_positive_poles
end AdS5CFT4.Protected.BoundaryTT
