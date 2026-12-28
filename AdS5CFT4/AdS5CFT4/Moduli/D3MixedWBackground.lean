import AdS5CFT4.Moduli.D3ProbeTenInvariant
import AdS5CFT4.Moduli.D3ClusterProbeOneLoop
/-! A genuine selected mixed Coulomb background: spatial F₁₂=a,
∂₃ X⁵=b, all other derivative entries zero. Constant displacements
to source blocks are orthogonal to X⁵, so the actual finite-color
W Hessian has local mass-squared M_i²+(bz x₃)² at field scaling z.
No arbitrary noncommuting or higher-derivative field theory is assumed.
-/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeGrad
open Real Filter Matrix Finset Multi
open scoped Topology BigOperators
open CoulombDilaton (η sign)
def selectedMag(a:ℝ):Mat:=fun i j=>if i=1∧j=2 then a else if i=2∧j=1 then -a else 0
def selectedGrad(b:ℝ):Grad:=fun i j=>if i=3∧j=5 then b else 0
theorem selected_skew(a:ℝ)(i j:Fin 4):selectedMag a j i= -selectedMag a i j:=by
  fin_cases i <;>fin_cases j <;>simp [selectedMag]
theorem selected_mixed_invariant(a b:ℝ):
    mixedInvariant (gradMixed (selectedGrad b)) (fieldMixed (selectedMag a))=(a^2-b^2)^2:=by
  rw [expanded_mixed_invariant]
  unfold gradMixed gradGram fieldMixed
  rw [actual_four_det]
  unfold minorThree
  norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,η,sign,Matrix.diagonal_apply,
    selectedGrad,selectedMag,Matrix.transpose_apply]
  ring

def unitScalar:RealSix:=fun i=>if i=5 then 1 else 0
def probeProfile(p:RealSix)(b z x:ℝ):RealSix:=p+(b*z*x) • unitScalar
theorem actual_linear_mass_profile {p q:RealSix}(orth:p 5=q 5)(b z x:ℝ):
    massSq (probeProfile p b z x-q)=massSq (p-q)+(b*z)^2*x^2:=by
  unfold probeProfile unitScalar massSq
  norm_num [Fin.sum_univ_succ,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,orth]
  ring
theorem original_finite_root_mass_profile {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(orth:∀i,p 5=v i 5)(i:Fin K)(a:Fin (m i))(b z x:ℝ):
    massSq (displacement (splitStack m e v (probeProfile p b z x)) 0 (e ⟨i,a⟩).succ)=
      (rootM p (v i))^2+(b*z)^2*x^2:=by
  have E:displacement (splitStack m e v (probeProfile p b z x)) 0 (e ⟨i,a⟩).succ=
    probeProfile p b z x-v i:=by
    funext I
    change splitStack m e v (probeProfile p b z x) 0 I-
      splitStack m e v (probeProfile p b z x) (e ⟨i,a⟩).succ I=_
    simp [splitStack]
  rw [E,actual_linear_mass_profile (orth i)]
  unfold rootM
  rw [sq_sqrt (show 0≤massSq (p-v i) by unfold massSq; positivity)]
def selectedProbeDiff {K:ℕ}(gs α:ℝ)(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(a b z:ℝ):ℝ:=
  mixedLagrangian (Probe4.tension3 gs α) (probeH gs α m v p) z
    (stringScale α • selectedGrad b) (stringScale α • selectedMag a)-
  mixedLagrangian (Probe4.tension3 gs α) 1 z
    (stringScale α • selectedGrad b) (stringScale α • selectedMag a)
theorem selected_probe_quartic {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i)(a b:ℝ):
    Tendsto (fun z=>selectedProbeDiff gs α m v p a b z/z^4) (𝓝[≠]0)
      (𝓝 ((∑i:Fin K,(m i:ℝ)/(16*π^2*(rootM p (v i))^4))*(a^2-b^2)^2)):=by
  have J:=finite_stack_mixed_dictionary gp ap m v p reg (selectedGrad b) (selectedMag a) (selected_skew a)
  rw [selected_mixed_invariant] at J
  exact J
#print axioms selected_mixed_invariant
#print axioms original_finite_root_mass_profile
#print axioms selected_probe_quartic
end AdS5CFT4.Moduli.ProbeGrad
