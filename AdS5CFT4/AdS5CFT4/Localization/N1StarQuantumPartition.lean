import AdS5CFT4.Localization.N1StarQuantumWall
/-! # Modular permutations and all equal-block massive-vacuum weak limits
Selected exact W formula from ADK Eq.4.2 remains physical input.
For p q=N, actual cusp limit of the difference from the confining
vacuum agrees with the classical q copies of the p-dimensional
irrep value (all partitions were constructed separately).
For Higgs and j=0 confining branch, actual S exchanges them and
the magnitude of their wall difference multiplied by Im τ, as
required in the fixed physical mass normalization, is invariant.
Actual T cycles the confining labels. Quantum phase classification
and nonperturbative derivation of W are not inferred.
-/
noncomputable section
open UpperHalfPlane EisensteinSeries ModularGroup Filter
open scoped Topology Real MatrixGroups
namespace AdS5CFT4.Localization.N1StarQuantumPartition
open N1StarEisenstein N1StarQuantumWall Complex

def equalBranch(p d:ℕ)(P:0<p)(D:0<d)(j:ℕ)(z:ℍ):ℂ:=
  difference ((p:ℝ)/d) ((j:ℝ)/d) (by positivity) z
theorem equal_branch_constant(p d:ℕ)(P:0<p)(D:0<d)(j:ℕ):
    Tendsto (equalBranch p d P D j) atImInfty (𝓝 (1-(p:ℂ)/d)):=by
  change Tendsto (difference ((p:ℝ)/d) ((j:ℝ)/d) (by positivity)) atImInfty _
  simpa using constant_term ((p:ℝ)/d) ((j:ℝ)/d) (by positivity)
def equalWall(p d:ℕ)(P:0<p)(D:0<d)(m g:ℝ)(j:ℕ)(z:ℍ):ℂ:=
  physicalPrefactor (p*d) m g*(equalBranch p d P D j z-confine (p*d) (Nat.mul_pos P D) 0 z)
theorem equal_wall_limit(p d:ℕ)(P:0<p)(D:0<d)(m g:ℝ)(j:ℕ):
    Tendsto (equalWall p d P D m g j) atImInfty
      (𝓝 ((d:ℂ)*((-m^3*(p:ℝ)*((p:ℝ)^2-1)/(24*g^2):ℝ):ℂ))):=by
  have H:=((equal_branch_constant p d P D j).sub
    (confine_constant (p*d) (Nat.mul_pos P D) 0)).const_mul (physicalPrefactor (p*d) m g)
  have E:physicalPrefactor (p*d) m g*(1-(p:ℂ)/d-(1-1/((p*d:ℕ):ℂ)))=
      (d:ℂ)*((-m^3*(p:ℝ)*((p:ℝ)^2-1)/(24*g^2):ℝ):ℂ):=by
    unfold physicalPrefactor
    push_cast
    by_cases G:g=0
    · simp [G]
    · field_simp [Complex.ofReal_ne_zero.mpr G,show (p:ℂ)≠0 by exact_mod_cast P.ne',
        show (d:ℂ)≠0 by exact_mod_cast D.ne']
      <;>ring
  rw [E] at H
  exact H
theorem equal_partition_classical(p d:ℕ)(P:0<p)(D:0<d)(m g:ℝ)(j:ℕ):
    Tendsto (equalWall p d P D m g j) atImInfty
      (𝓝 ((d:ℂ)*(((2*Real.sqrt 2/g^2:ℝ):ℂ)*
        N1StarPotential.W (N1StarD5Potential.chiralMass m)
        (N1StarVacuum.chiral (N1StarD5Potential.chiralMass m) (RankJumpNahm.X p))
        (N1StarVacuum.chiral (N1StarD5Potential.chiralMass m) (RankJumpNahm.Y p))
        (N1StarVacuum.chiral (N1StarD5Potential.chiralMass m) (RankJumpNahm.Z p))))):=by
  rw [classical_value]
  exact equal_wall_limit p d P D m g j

theorem confine_zero_formula(n:ℕ)(N:0<n)(z:ℍ):
    confine n N 0 z=difference (n:ℝ)⁻¹ 0 (by positivity) z:=by
  simp [confine,confScale,difference,one_div]
theorem higgs_S(n:ℕ)(N:0<n)(z:ℍ):
    higgs n N (S • z)=(z:ℂ)^2*confine n N 0 z:=by
  rw [confine_zero_formula,higgs,cancel_anomaly]
theorem confine_zero_S(n:ℕ)(N:0<n)(z:ℍ):
    confine n N 0 (S • z)=(z:ℂ)^2*higgs n N z:=by
  rw [confine_zero_formula,cancel_anomaly]
  simp [higgs]
def reducedWallTension(n:ℕ)(N:0<n)(z:ℍ):ℝ:=z.im*‖higgs n N z-confine n N 0 z‖
theorem actual_S_tension(n:ℕ)(N:0<n)(z:ℍ):
    reducedWallTension n N (S • z)=reducedWallTension n N z:=by
  unfold reducedWallTension
  rw [higgs_S,confine_zero_S,←mul_sub,norm_mul,norm_pow,norm_sub_rev,ModularGroup.im_smul_eq_div_normSq,
    ModularGroup.denom_S,Complex.normSq_eq_norm_sq]
  have H:‖(z:ℂ)‖≠0:=norm_ne_zero_iff.mpr z.ne_zero
  field_simp [H]

theorem confine_T_shift(n:ℕ)(N:0<n)(j:ℕ)(z:ℍ):
    confScale n N j (T • z)=confScale n N (j+1) z:=by
  apply UpperHalfPlane.ext
  rw [modular_T_smul]
  simp [confScale,affine]
  push_cast
  field_simp [show (n:ℂ)≠0 by exact_mod_cast N.ne']
  <;>ring
theorem confine_T(n:ℕ)(N:0<n)(j:ℕ)(z:ℍ):
    confine n N j (T • z)=confine n N (j+1) z:=by
  unfold confine
  rw [E2_T_smul,confine_T_shift]
theorem confine_cycle_shift(n:ℕ)(N:0<n)(j:ℕ)(z:ℍ):
    confScale n N (j+n) z=T • confScale n N j z:=by
  apply UpperHalfPlane.ext
  rw [modular_T_smul]
  simp [confScale,affine]
  push_cast
  field_simp [show (n:ℂ)≠0 by exact_mod_cast N.ne']
  <;>ring
theorem confine_cycle(n:ℕ)(N:0<n)(j:ℕ)(z:ℍ):
    confine n N (j+n) z=confine n N j z:=by
  unfold confine
  rw [confine_cycle_shift,E2_T_smul]

#print axioms equal_partition_classical
#print axioms higgs_S
#print axioms confine_zero_S
#print axioms actual_S_tension
#print axioms confine_T
#print axioms confine_cycle
end AdS5CFT4.Localization.N1StarQuantumPartition
