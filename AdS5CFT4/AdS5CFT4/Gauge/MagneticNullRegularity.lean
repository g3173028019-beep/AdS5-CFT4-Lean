import AdS5CFT4.Gauge.MagneticNullPolarization

/-! Exact infrared regularity selection for the independent null
STU electric polarizations. In the specified natural warped null
coframe e⁺=√P du, e⁻=√P(dv+h du/2), the electric amplitude is E_i/√P.
A nonzero tracefree amplitude necessarily diverges in this frame at
the IR end; the physical singlet decays. This is not a statement
about all scalar curvature invariants or all possible charged
solutions outside this ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real Set Filter
open scoped Topology

theorem actual_null_frame {P:ℝ} (hp:0<P) (h du dv:ℝ) :
    2*(sqrt P*du)*(sqrt P*(dv+h*du/2))=2*P*du*dv+P*h*du^2:=by
  linear_combination (norm:=ring_nf) (2*du*dv+h*du^2)*sq_sqrt hp.le

theorem actual_electric_frame {P:ℝ} (hp:0<P) (E dr1 dr2 du1 du2:ℝ) :
    (E/sqrt P)*(dr1*(sqrt P*du2)-dr2*(sqrt P*du1))=
    E*(dr1*du2-dr2*du1):=by
  have h:sqrt P≠0:=(sqrt_pos.2 hp).ne'
  field_simp [h]

def frameNorm (A:ℝ) (E:Fin 3→ℝ→ℝ) (rho:ℝ):ℝ:=
  normE (fun i=>E i rho)/P0 A rho

theorem frame_measured (A:ℝ) (E:Fin 3→ℝ→ℝ) (rho:ℝ) :
    frameNorm A E rho=∑i:Fin 3,(E i rho/sqrt (P0 A rho))^2:=by
  unfold frameNorm normE
  rw [Finset.sum_div]
  simp_rw [div_pow,sq_sqrt (show 0≤P0 A rho by exact (exp_pos _).le)]

theorem norm_strict {p:Three} (hp:p≠0) : 0<normE p:=by
  have hn:0≤normE p:=norm_nonneg p
  by_contra h
  have h0: normE p≤0:=le_of_not_gt h
  apply hp
  funext i
  have H:p i^2≤normE p:=Finset.single_le_sum (fun j _=>sq_nonneg (p j)) (Finset.mem_univ i)
  have J:p i^2=0:=le_antisymm (H.trans h0) (sq_nonneg _)
  exact mul_self_eq_zero.mp (by simpa [pow_two] using J)

theorem measured_decomposition {k:ℝ} {E:Fin 3→ℝ→ℝ} (e:polarEq k E)
    (A rho:ℝ) :
    frameNorm A E rho =
      3*(average E 0)^2*exp (2*(2*k-A)*rho)+
      normE (fun i=>plane E i 0)*exp (-2*(k+A)*rho) := by
  have P:∑i:Fin 3,plane E i 0=0:=plane_trace E 0
  have H:normE (fun i=>E i rho)=
      3*(average E 0*exp (2*k*rho))^2+
      normE (fun i=>plane E i 0)*(exp (-k*rho))^2:=by
    unfold normE
    simp_rw [complete_polarization e rho]
    simp only [Fin.sum_univ_three] at P ⊢
    linear_combination (norm:=ring_nf) (2*average E 0*exp (2*k*rho)*exp (-k*rho))*P
  rw [frameNorm,H,P0,add_div]
  congr 1
  · have he : exp ((2:ℝ)*(2*k*rho)-2*A*rho)=exp (2*(2*k-A)*rho):=by congr 1 <;> ring
    rw [mul_pow,←exp_natCast_mul,mul_div_assoc,mul_div_assoc,←exp_sub]
    push_cast
    rw [he]
    ring
  · rw [←exp_natCast_mul,mul_div_assoc,←exp_sub]
    congr 2
    push_cast
    ring

theorem singlet_decays {k A:ℝ} (ha:0<A) (h: A<2*k)
    {E:Fin 3→ℝ→ℝ} (e:polarEq k E)
    (p0:(fun i=>plane E i 0)=0) : Tendsto (frameNorm A E) atBot (𝓝 0) := by
  have pos:0<2*(2*k-A):=by linarith
  have H:= (tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos pos).2 tendsto_id)).const_mul (3*(average E 0)^2)
  have Eq:(frameNorm A E)=(fun rho=>3*(average E 0)^2*exp (2*(2*k-A)*rho)):=by
    funext rho
    rw [measured_decomposition e A rho,p0]
    simp [normE]
  rw [Eq]
  simpa [Function.comp_def] using H

theorem tracefree_diverges {k A:ℝ} (hk:0<k) (ha:0<A)
    {E:Fin 3→ℝ→ℝ} (e:polarEq k E)
    (p0:(fun i=>plane E i 0)≠0) : Tendsto (frameNorm A E) atBot atTop := by
  have neg:-2*(k+A)<0:=by linarith
  have ppos:=norm_strict p0
  have H:=(tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg neg)).const_mul_atTop ppos
  apply tendsto_atTop_mono' _ _ H
  filter_upwards [] with rho
  rw [measured_decomposition e A rho]
  exact le_add_of_nonneg_left (by positivity)

theorem bounded_IR_forces_singlet {k A:ℝ} (hk:0<k) (ha:0<A)
    {E:Fin 3→ℝ→ℝ} (e:polarEq k E)
    (bound:∃C:ℝ,∀ᶠrho in atBot,frameNorm A E rho≤C) :
    (fun i=>plane E i 0)=0:=by
  by_contra h
  obtain ⟨C,H⟩:=bound
  have Z:∀ᶠrho in atBot,C+1≤frameNorm A E rho:=
    (tracefree_diverges hk ha e h).eventually_ge_atTop (C+1)
  obtain ⟨rho,h1,h2⟩:=(H.and Z).exists
  linarith

#print axioms actual_null_frame
#print axioms measured_decomposition
#print axioms tracefree_diverges
#print axioms bounded_IR_forces_singlet
end AdS5CFT4.Gauge.MagneticNull
