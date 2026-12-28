import AdS5CFT4.Moduli.D3MultiScalarBarrier
/-! Finite compact truncated regular domain, with an arbitrary
positive deleted-ball radius at each finite source. A positive
penalized maximum that is negative/nonpositive on the outer and
inner boundaries must be a genuine local maximum in the open
regular region. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.StaticScalar
open Real Set Filter Finset
open scoped Topology BigOperators

def region {K:ℕ}(P:Fin K→D3Transverse)(ρ:Fin K→ℝ)(R:ℝ):Set D3Transverse:=
    {y|‖y‖≤R ∧ ∀j,ρ j≤‖y-P j‖}

def inside {K:ℕ}(P:Fin K→D3Transverse)(ρ:Fin K→ℝ)(R:ℝ):Set D3Transverse:=
    {y|‖y‖<R ∧ ∀j,ρ j<‖y-P j‖}

theorem region_compact {K:ℕ}(P:Fin K→D3Transverse)(ρ:Fin K→ℝ)(R:ℝ):
    IsCompact (region P ρ R):=by
  have E:region P ρ R=Metric.closedBall 0 R∩⋂j:Fin K,{y:D3Transverse|ρ j≤‖y-P j‖}:=by
    ext y
    simp [region,Metric.mem_closedBall,dist_eq_norm]
  rw [E]
  exact (isCompact_closedBall _ _).inter_right (isClosed_iInter (fun j=>isClosed_le continuous_const
    ((continuous_id.sub continuous_const).norm)))

theorem inside_open {K:ℕ}(P:Fin K→D3Transverse)(ρ:Fin K→ℝ)(R:ℝ):
    IsOpen (inside P ρ R):=by
  have E:inside P ρ R={y:D3Transverse|‖y‖<R}∩⋂j:Fin K,{y:D3Transverse|ρ j<‖y-P j‖}:=by
    ext y
    simp [inside]
  rw [E]
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite (fun j=>isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)))

theorem inside_sub {K:ℕ}(P:Fin K→D3Transverse)(ρ:Fin K→ℝ)(R:ℝ):
    inside P ρ R⊆region P ρ R:=fun y h=>⟨h.1.le,fun j=>(h.2 j).le⟩

theorem region_reg {K:ℕ}(P:Fin K→D3Transverse)(ρ:Fin K→ℝ)(R:ℝ)(rp:∀j,0<ρ j):
    region P ρ R⊆regular P:=by
  intro y hy
  rintro ⟨j,e⟩
  have h:=hy.2 j
  rw [←e,sub_self,norm_zero] at h
  linarith [rp j]

theorem boundary_or_inside {K:ℕ}(P:Fin K→D3Transverse)(ρ:Fin K→ℝ)(R:ℝ)
    {y:D3Transverse}(hy:y∈region P ρ R):
    y∈inside P ρ R ∨ ‖y‖=R ∨ ∃j,‖y-P j‖=ρ j:=by
  by_cases e:‖y‖=R
  · exact Or.inr (Or.inl e)
  by_cases f:∃j,‖y-P j‖=ρ j
  · exact Or.inr (Or.inr f)
  refine Or.inl ⟨lt_of_le_of_ne hy.1 e,?_⟩
  intro j
  exact lt_of_le_of_ne (hy.2 j) (fun E=>f ⟨j,E.symm⟩)

theorem no_positive_strict_penalized {K:ℕ}(P:Fin K→D3Transverse)(ρ:Fin K→ℝ)(R:ℝ)
    (rp:∀j,0<ρ j){f:D3Transverse→ℝ}{d:Grad}{D:Hess}
    (jets:Jets (regular P) f d D)(cont:ContinuousOn f (regular P))
    (harm:∀y∈regular P,lap D y=0)
    (ε δ:ℝ)(dp:0<δ)
    (outer:∀y∈region P ρ R,‖y‖=R→penalized P f ε δ R y≤0)
    (inner:∀y∈region P ρ R,(∃j,‖y-P j‖=ρ j)→penalized P f ε δ R y≤0)
    {y:D3Transverse}(hy:y∈region P ρ R):penalized P f ε δ R y≤0:=by
  by_contra! H
  let v:=penalized P f ε δ R
  have V:ContinuousOn v (region P ρ R):=(penalized_cont P cont ε δ R).mono (region_reg P ρ R rp)
  obtain ⟨w,hw,M⟩:=(region_compact P ρ R).exists_isMaxOn ⟨y,hy⟩ V
  have wpos:0<v w:=H.trans_le (M hy)
  have wi:w∈inside P ρ R:=by
    rcases boundary_or_inside P ρ R hw with a|b|c
    · exact a
    · exact (not_le_of_gt wpos (outer w hw b)).elim
    · exact (not_le_of_gt wpos (inner w hw c)).elim
  have hm:IsLocalMax v w:=by
    change ∀ᶠ t in 𝓝 w,v t≤v w
    filter_upwards [(inside_open P ρ R).mem_nhds wi] with t ht
    exact M (inside_sub P ρ R ht)
  have wr:=region_reg P ρ R rp hw
  have S:=local_maximum_trace_nonpositive (regular_open P) (penalized_jets P jets ε δ R) wr hm
  rw [penalized_laplacian P D ε δ wr (harm w wr)] at S
  linarith

#print axioms region_compact
#print axioms inside_open
#print axioms boundary_or_inside
#print axioms no_positive_strict_penalized
end AdS5CFT4.Moduli.Multi.StaticScalar
