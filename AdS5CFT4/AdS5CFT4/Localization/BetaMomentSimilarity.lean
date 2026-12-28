import AdS5CFT4.Localization.BetaMomentMetric
/-! A literal complex-gauge similarity transporting the ordinary
D-flat matrix moment map produces the metric-adjoint moment map for
G=S†S. This bridges actual complex color similarity and the already
verified finite positive-metric uniqueness theorem. -/
open Matrix Finset Complex
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace AdS5CFT4.Localization.BetaMoment
def sim{d:ℕ}(S SI A:MatC d):MatC d:=S*A*SI
lemma sim_mul{d:ℕ}(S SI A B:MatC d)(R:SI*S=1):
    sim S SI (A*B)=sim S SI A*sim S SI B:=by
  unfold sim
  calc
    _=S*(A*(SI*S)*B)*SI:=by rw [R,mul_one]
    _=_:=by simp only [Matrix.mul_assoc]
lemma sim_pull{d:ℕ}(S SI A:MatC d)(L:SI*S=1):
    sim SI S (sim S SI A)=A:=by
  unfold sim
  calc
    _=(SI*S)*A*(SI*S):=by simp only [Matrix.mul_assoc]
    _=_:=by simp [L]
lemma sim_adjoint_pull{d:ℕ}(S SI A:MatC d):
    sim SI S (sim S SI A)ᴴ=adjMetric (Sᴴ*S) (SI*SIᴴ) A:=by
  unfold sim adjMetric
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
lemma gram_inverse{d:ℕ}(S SI:MatC d)(R:S*SI=1)(L:SI*S=1):
    (SI*SIᴴ)*(Sᴴ*S)=1:=by
  calc
    _=SI*((SIᴴ*Sᴴ)*S):=by simp only [Matrix.mul_assoc]
    _=_:=by rw [←Matrix.conjTranspose_mul,R,Matrix.conjTranspose_one,one_mul,L]
lemma true_gram_positive{d:ℕ}(S SI:MatC d)(R:S*SI=1)(L:SI*S=1):
    (Sᴴ*S).PosDef:=by
  let U:(MatC d)ˣ:=⟨S,SI,R,L⟩
  have I:IsUnit S:=⟨U,rfl⟩
  apply (Matrix.posSemidef_conjTranspose_mul_self S).posDef_iff_isUnit.mpr
  rw [←Matrix.star_eq_conjTranspose]
  exact I.star.mul I
lemma metric_moment_pull{d m:ℕ}(S SI:MatC d)(R:S*SI=1)(L:SI*S=1)(A:Fin m→MatC d):
    sim SI S (normalMoment (fun r↦sim S SI (A r)))=
      metricMoment (Sᴴ*S) (SI*SIᴴ) A:=by
  unfold sim normalMoment metricMoment
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sub,Matrix.sub_mul]
  apply sum_congr rfl
  intro r _
  change sim SI S (sim S SI (A r) * (sim S SI (A r))ᴴ)-
    sim SI S ((sim S SI (A r))ᴴ * sim S SI (A r))=_
  rw [sim_mul SI S _ _ R,sim_mul SI S _ _ R,sim_pull S SI _ L,sim_adjoint_pull]
/-- Every actual ordinary D-flat family which stays D-flat under a
specified invertible complex similarity has its positive Gram S†S
commuting with every original color matrix. -/
theorem actual_similarity_commutes{d m:ℕ}(S SI:MatC d)(R:S*SI=1)(L:SI*S=1)(A:Fin m→MatC d)
    (D0:normalMoment A=0)(D1:normalMoment (fun r↦sim S SI (A r))=0)(r:Fin m):
    Commute (Sᴴ*S) (A r):=by
  have P:=true_gram_positive S SI R L
  have J:=gram_inverse S SI R L
  have M:=metric_moment_pull S SI R L A
  rw [D1] at M
  have D:metricMoment (Sᴴ*S) (SI*SIᴴ) A=0:=by simpa [sim] using M.symm
  exact actual_metric_commutes _ _ P J A D0 D r
#print axioms true_gram_positive
#print axioms actual_similarity_commutes
end AdS5CFT4.Localization.BetaMoment
