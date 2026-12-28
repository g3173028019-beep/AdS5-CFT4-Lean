import AdS5CFT4.Gauge.STUDiffusionSymmetry
/-! Selected momentum-orthogonal boundary diffusion operator, with
driving forces explicitly projected to the no-force electric sector
where the actual regular horizon DC readout applies. The local
constitutive continuation to slow gradients is a physical input;
this is not an assertion of full thermal-electric transport or a
bulk longitudinal QNM. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Moduli.STU
open scoped BigOperators

def mobility(n σ E:Vec):Vec:=project n (diagApply σ (project n E))
def chargeSusceptibility(K s:ℝ)(x u:Vec):Vec:=fun i=>betaResponse x u i/(2*K*s)
def diffusionOp(K s T:ℝ)(x n σ u:Vec):Vec:=
    fun i=>T*mobility n σ (chargeSusceptibility K s x u) i

theorem project_pairing(n E F:Vec):
    dot E (project n F)=dot (project n E) F:=by
  unfold project dot
  simp [Fin.sum_univ_three]
  ring
theorem mobility_symmetric(n σ E F:Vec):dot E (mobility n σ F)=dot F (mobility n σ E):=by
  unfold mobility
  rw [project_pairing,project_pairing]
  unfold dot diagApply
  simp [Fin.sum_univ_three]
  ring
theorem mobility_power(n σ E:Vec):
    dot E (mobility n σ E)=∑i:Fin 3,σ i*(project n E i)^2:=by
  unfold mobility
  rw [project_pairing]
  unfold dot diagApply
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem mobility_positive(n σ E:Vec)(hσ:∀i,0<σ i)(hn:project n E≠0):
    0<dot E (mobility n σ E):=by
  rw [mobility_power]
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hn
  have e:project n E i≠0:=by simpa using hi
  exact Finset.sum_pos' (fun i _=>mul_nonneg (hσ i).le (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_pos (hσ i) (sq_pos_of_ne_zero e)⟩

theorem actual_charge_susceptibility {K s:ℝ}{x:Vec}(kp:0<K)(sp:0<s)(dp:0<tempFactor x)(u:Vec):
    chargeSusceptibility K s x (physicalChargeTangent K s x (inverseDrift x u))=
      betaResponse x u:=by
  have E:physicalChargeTangent K s x (inverseDrift x u)=fun i=>2*K*s*u i:=by
    funext i
    have j:=congrFun (isochoric_right_inverse dp u) i
    unfold isochoricDrift at j
    unfold physicalChargeTangent
    rw [j]
  rw [E]
  funext i
  unfold chargeSusceptibility
  rw [betaResponse_scale]
  change (2*K*s*betaResponse x u i)/(2*K*s)=betaResponse x u i
  field_simp [kp.ne',sp.ne']

theorem susceptibility_pairing(K s:ℝ)(x u v:Vec):
    dot u (chargeSusceptibility K s x v)=dot u (betaResponse x v)/(2*K*s):=by
  unfold dot chargeSusceptibility
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem susceptibility_symmetric {x:Vec}(dp:0<tempFactor x)(K s:ℝ)(u v:Vec):
    dot u (chargeSusceptibility K s x v)=dot v (chargeSusceptibility K s x u):=by
  rw [susceptibility_pairing,susceptibility_pairing,betaResponse_symmetric dp]

theorem susceptibility_positive {K s:ℝ}{x:Vec}(kp:0<K)(sp:0<s)(dp:0<tempFactor x)
    (stab:x 0^2<2 ∧ x 0^2+x 1^2<2 ∧ 0<detPolynomial (fun i=>x i^2))
    (u:Vec)(un:u≠0):0<dot u (chargeSusceptibility K s x u):=by
  rw [susceptibility_pairing]
  exact div_pos (betaResponse_positive dp stab u un) (by positivity)

theorem diffusion_orthogonal {n:Vec}(hn:n≠0)(σ x u:Vec)(K s T:ℝ):
    dot n (diffusionOp K s T x n σ u)=0:=by
  have e:dot n (diffusionOp K s T x n σ u)=T*dot n (mobility n σ (chargeSusceptibility K s x u)):=by
    unfold dot diffusionOp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  unfold mobility
  rw [project_orthogonal hn,mul_zero]

/-- Any nonzero real normal mode of the selected, projected
constitutive law on a strictly stable state has positive diffusion
constant. This is a statement about that actual model, not about
the existence of its bulk dual modes. -/
theorem real_diffusion_eigenvalue_positive {K s T ell:ℝ}{x n σ u:Vec}
    (kp:0<K)(sp:0<s)(tp:0<T)(dp:0<tempFactor x)
    (stab:x 0^2<2 ∧ x 0^2+x 1^2<2 ∧ 0<detPolynomial (fun i=>x i^2))
    (hσ:∀i,0<σ i)(orth:dot n u=0)(un:u≠0)
    (eig:diffusionOp K s T x n σ u=fun i=>ell*u i):0<ell:=by
  let B:=chargeSusceptibility K s x u
  have BP:0<dot B u:=by rw [dot_comm];exact susceptibility_positive kp sp dp stab u un
  have PP:project n B≠0:=by
    intro E
    have H:=project_pairing n u B
    rw [project_source n u orth,E] at H
    simp [dot] at H
    have H':dot B u=0:=(dot_comm _ _).trans H.symm
    exact (ne_of_gt BP) H'
  have M:=mobility_positive n σ B hσ PP
  have A:dot B (diffusionOp K s T x n σ u)=T*dot B (mobility n σ B):=by
    unfold dot diffusionOp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [B]
    ring
  have E:dot B (fun i=>ell*u i)=ell*dot B u:=by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eig,E] at A
  have P:0<ell*dot B u:=by rw [A];exact mul_pos tp M
  exact (mul_pos_iff_of_pos_right BP).mp P
#print axioms actual_charge_susceptibility
#print axioms mobility_power
#print axioms real_diffusion_eigenvalue_positive
end AdS5CFT4.Gauge.STUDC
