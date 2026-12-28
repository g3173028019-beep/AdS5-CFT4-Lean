import AdS5CFT4.Moduli.D3ChargedSolution

/-! Converse in static, homogeneous, electric EF areal gauge. Only the
actual Gauss law, one angular Einstein component and two horizon data are
needed. Differentiability of the electric field is explicit: a totalized
derivative vanishing on its own must *not* imply constancy. -/
noncomputable section
namespace AdS5CFT4.Moduli.Charge
open Black Black.Ix Filter Set
open scoped Topology

theorem electric_unique {L H : ℝ} (hL : 0<L) (hH : 0<H) (a : ℝ) (f A E : ℝ→ℝ)
    (hA : ∀t>0,HasDerivAt A (E t) t) (hE : ∀t>0,DifferentiableAt ℝ E t)
    (gauss : ∀t>0,divF L f A t v=0) (gauge : A H=0) (hflux : E H=fluxE a H)
    {u : ℝ} (hu : 0<u) : E u=fluxE a u ∧ A u=phi H a u := by
  let C := fun t : ℝ ↦ -(t/L)^3*E t
  have dc (t : ℝ) (ht : 0<t) : deriv C t=0 := by
    have h := gauss t ht
    rwa [maxwell_components hL ht f A E hA,if_pos rfl] at h
  have hc : EqOn C (fun _ ↦ C H) (Ioi 0) := isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
    (fun t ht ↦ by apply DifferentiableAt.differentiableWithinAt; have h := hE t ht; unfold C; fun_prop)
    (differentiableOn_const _) (fun t ht ↦ by rw [dc t ht,deriv_const]) hH rfl
  have ee (t : ℝ) (ht : 0<t) : E t=fluxE a t := by
    have h := hc ht
    change -(t/L)^3*E t = -(H/L)^3*E H at h
    rw [hflux] at h
    unfold fluxE at h ⊢
    field_simp [hL.ne',ht.ne',hH.ne'] at h ⊢
    linarith
  refine ⟨ee _ hu,?_⟩
  have eqn : EqOn A (phi H a) (Ioi 0) := isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
    (fun t ht ↦ (hA _ ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (electric_gauge H a ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hA _ ht).deriv,(electric_gauge H a ht).deriv,ee _ ht])
    hH (by simp [gauge,phi])
  exact eqn hu

theorem radial_metric_unique {L H : ℝ} (hL : 0<L) (hH : 0<H) (a : ℝ)
    (f d dd A E : ℝ→ℝ) (h1 : ∀t>0,HasDerivAt f (d t) t) (h2 : ∀t>0,HasDerivAt d (dd t) t)
    (hA : ∀t>0,HasDerivAt A (E t) t) (hE : ∀t>0,DifferentiableAt ℝ E t)
    (gauss : ∀t>0,divF L f A t v=0) (gauge : A H=0) (hflux : E H=fluxE a H)
    (horizon : f H=0)
    (sx : ∀t>0,ricci L f t (x 0) (x 0)=
      (-4/L^2)*metric L t (f t) (x 0) (x 0)+source L t (f t) (exF A t) (x 0) (x 0))
    {u : ℝ} (hu : 0<u) : f u=blackF L (horizonM L H a) a u ∧ A u=phi H a u := by
  have em := fun {t : ℝ} (ht : 0<t) ↦ electric_unique hL hH a f A E hA hE gauss gauge hflux ht
  refine ⟨?_,(em hu).2⟩
  let sol := blackF L (horizonM L H a) a
  let rel := fun t ↦ t^2*(f t-sol t)
  have hsol : ∀ t>0, HasDerivAt sol (jetF L (horizonM L H a) a t) t :=
    fun _ ht ↦ blackF_jet _ _ _ ht
  have const (t : ℝ) (ht : 0<t) : HasDerivAt rel 0 t := by
    have s1 := sx t ht
    have s2 := charged_Einstein hL ht H (horizonM L H a) a (x 0) (x 0)
    rw [genuine_ricci hL ht h1 (h2 _ ht),
      show exF A t=electric (fluxE a t) from funext₂ (fun i j ↦ by
        rw [exterior_electric (hA _ ht), (em ht).1]),source_components] at s1
    rw [genuine_ricci hL ht hsol (blackF_jet2 L (horizonM L H a) a ht),
      show exF (phi H a) t=electric (fluxE a t) from funext₂ (exterior_electric (electric_gauge H a ht)),
      source_components] at s2
    change _ = -4/L^2 * metric L t (sol t) _ _ + sourceCoeff L t (sol t) (fluxE a t) _ _ at s2
    simp [sourceCoeff,metric,ricciComp] at s1 s2
    apply (((hasDerivAt_id t).pow 2).mul ((h1 t ht).sub (hsol t ht))).congr_deriv
    simp
    field_simp [hL.ne'] at s1 s2
    apply mul_left_cancel₀ (show 6*L^2≠0 by positivity)
    linear_combination t*(s2-s1)
  have hz := (charged_horizon hL hH a).1
  have hs : EqOn rel (fun _ ↦ 0) (Ioi 0) := isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
    (fun t ht ↦ (const t ht).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun t ht ↦ by rw [(const t ht).deriv,deriv_const])
    hH (by simp [rel,sol,horizon,hz])
  have he := hs hu
  change u^2*(f u-sol u)=0 at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hu.ne')))
  
#print axioms radial_metric_unique
end AdS5CFT4.Moduli.Charge
