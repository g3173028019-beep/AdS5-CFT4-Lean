import AdS5CFT4.Localization.N1StarEisenstein
import AdS5CFT4.Localization.N1StarPartition
import AdS5CFT4.Localization.N1StarD5Potential
/-! # Selected N=1* exact quantum vacuum superpotentials
Physical input from Aharony–Dorey–Kumar hep-th/0006008 Eq.4.2:
in their modular scheme the vacuum W is (N³/24) m̃1m̃2m̃3
times E₂(τ)−(p/q)E₂((pτ+j)/q), pq=N. Their physical mass
conversion m̃1m̃2m̃3=m³/(gYM² N) yields the prefactor below.
Only vacuum differences are independent of possible common
holomorphic additive terms. We check the actual weak limit,
first convergent ordinary/fractional q coefficients and the
classical finite-rank vacuum difference. Not a derivation
of the exact nonperturbative superpotential itself.
-/
noncomputable section
open UpperHalfPlane EisensteinSeries Filter
open scoped Topology Real
namespace AdS5CFT4.Localization.N1StarQuantumWall
open N1StarEisenstein Complex

def higgs(n:ℕ)(N:0<n)(z:ℍ):ℂ:=difference n 0 (by exact_mod_cast N) z
def confScale(n:ℕ)(N:0<n)(j:ℕ)(z:ℍ):ℍ:=
  affine (1/(n:ℝ)) ((j:ℝ)/n) (by positivity) z
def confine(n:ℕ)(N:0<n)(j:ℕ)(z:ℍ):ℂ:=E2 z-(1/(n:ℂ))*E2 (confScale n N j z)
theorem confine_infty(n:ℕ)(N:0<n)(j:ℕ):
    Tendsto (confScale n N j) atImInfty atImInfty:=affine_infty (1/(n:ℝ)) ((j:ℝ)/n) (by positivity)
theorem higgs_constant(n:ℕ)(N:0<n):Tendsto (higgs n N) atImInfty (𝓝 (1-(n:ℂ))):=by
  exact constant_term (n:ℝ) 0 (by exact_mod_cast N)
theorem confine_constant(n:ℕ)(N:0<n)(j:ℕ):
    Tendsto (confine n N j) atImInfty (𝓝 (1-1/(n:ℂ))):=by
  have T:=tendsto_E2_atImInfty.sub ((tendsto_E2_atImInfty.comp (confine_infty n N j)).const_mul (1/(n:ℂ)))
  change Tendsto (fun z:ℍ↦E2 z-(1/(n:ℂ))*E2 (confScale n N j z)) atImInfty _
  simpa [Function.comp_def] using T
theorem higgs_q(n:ℕ)(N:0<n)(z:ℍ):
    q (affine n 0 (by exact_mod_cast N) z)=(q z)^n:=by
  unfold q affine Function.Periodic.qParam
  simp only [UpperHalfPlane.coe_mk,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_zero,add_zero,div_one]
  rw [←Complex.exp_natCast_mul]
  congr 1;ring
theorem confine_q_root(n:ℕ)(N:0<n)(j:ℕ)(z:ℍ):
    (q (confScale n N j z))^n=q z:=by
  unfold q confScale affine Function.Periodic.qParam
  simp only [UpperHalfPlane.coe_mk,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_div,div_one]
  rw [←Complex.exp_natCast_mul]
  have E:(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I*((1/(n:ℂ))*(z:ℂ)+(j:ℂ)/n))=
      2*(Real.pi:ℂ)*Complex.I*(z:ℂ)+(j:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by
    field_simp [show (n:ℂ)≠0 by exact_mod_cast N.ne']
    <;>ring
  rw [E,Complex.exp_add,Complex.exp_natCast_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]
def first(z:ℍ):ℂ:=(E2 z-1)/q z
theorem first_lim:Tendsto first atImInfty (𝓝 (-24)):=first_q_limit
theorem first_factor(z:ℍ):E2 z-1=first z*q z:=by
  unfold first
  rw [div_mul_cancel₀ _ (q_ne z)]
theorem higgs_factored(n:ℕ)(N:0<n)(z:ℍ):
    (higgs n N z-(1-(n:ℂ)))/q z=
    first z-(n:ℂ)*first (affine n 0 (by exact_mod_cast N) z)*(q z)^(n-1):=by
  unfold higgs difference
  push_cast
  have E:q z^n=q z^(n-1)*q z:=by rw [←pow_succ,Nat.sub_add_cancel N]
  calc _ = ((E2 z-1)-(n:ℂ)*(E2 (affine n 0 (by exact_mod_cast N) z)-1))/q z := by ring
    _ = _ := by
      rw [first_factor z,first_factor (affine n 0 _ z),higgs_q n N,E]
      field_simp [q_ne z] <;> ring
theorem higgs_first{n:ℕ}(N:1<n):
    Tendsto (fun z:ℍ↦(higgs n (by omega) z-(1-(n:ℂ)))/q z) atImInfty (𝓝 (-24)):=by
  have T:Tendsto (fun z:ℍ↦q z^(n-1)) atImInfty (𝓝 (0:ℂ)):=by
    simpa [zero_pow (show n-1≠0 by omega)] using q_limit.pow (n-1)
  have Q:=first_lim.comp (affine_infty (n:ℝ) 0 (by positivity))
  have H:=first_lim.sub ((Q.const_mul (n:ℂ)).mul T)
  simpa [Function.comp_def,←higgs_factored n (by omega)] using H
theorem confine_factored(n:ℕ)(N:0<n)(j:ℕ)(z:ℍ):
    (confine n N j z-(1-1/(n:ℂ)))/q (confScale n N j z)=
    first z*q (confScale n N j z)^(n-1)-(1/(n:ℂ))*first (confScale n N j z):=by
  have E:q (confScale n N j z)^n=q (confScale n N j z)^(n-1)*q (confScale n N j z):=by
    rw [←pow_succ,Nat.sub_add_cancel N]
  unfold confine
  calc _ = ((E2 z-1)-(1/(n:ℂ))*(E2 (confScale n N j z)-1))/q (confScale n N j z):=by ring
    _ = _ := by
      rw [first_factor z,first_factor (confScale n N j z),←confine_q_root n N j z,E]
      field_simp [q_ne (confScale n N j z)] <;> ring
theorem confine_first{n:ℕ}(N:1<n)(j:ℕ):
    Tendsto (fun z:ℍ↦(confine n (by omega) j z-(1-1/(n:ℂ)))/q (confScale n (by omega) j z))
      atImInfty (𝓝 (24/(n:ℂ))):=by
  have Q:=q_limit.comp (confine_infty n (by omega) j)
  have T:Tendsto (fun z:ℍ↦q (confScale n (by omega) j z)^(n-1)) atImInfty (𝓝 (0:ℂ)):=by
    simpa [zero_pow (show n-1≠0 by omega),Function.comp_def] using Q.pow (n-1)
  have H:=(first_lim.mul T).sub ((first_lim.comp (confine_infty n (by omega) j)).const_mul (1/(n:ℂ)))
  have H' := H.congr' (Eventually.of_forall (fun z↦(confine_factored n (by omega) j z).symm))
  have E:(-24:ℂ)*0-(1/(n:ℂ))*(-24)=24/(n:ℂ):=by ring
  rw [E] at H'
  exact H'

def physicalPrefactor(n:ℕ)(m g:ℝ):ℂ:=((n:ℝ)^2*m^3/(24*g^2):ℝ)
def wall(n:ℕ)(N:0<n)(m g:ℝ)(j:ℕ)(z:ℍ):ℂ:=
  physicalPrefactor n m g*(higgs n N z-confine n N j z)
theorem wall_limit(n:ℕ)(N:0<n)(m g:ℝ)(j:ℕ):
    Tendsto (wall n N m g j) atImInfty (𝓝 ((-m^3*(n:ℝ)*((n:ℝ)^2-1)/(24*g^2):ℝ):ℂ)):=by
  have H:=((higgs_constant n N).sub (confine_constant n N j)).const_mul (physicalPrefactor n m g)
  have E:physicalPrefactor n m g*(1-(n:ℂ)-(1-1/(n:ℂ)))=
      ((-m^3*(n:ℝ)*((n:ℝ)^2-1)/(24*g^2):ℝ):ℂ):=by
    unfold physicalPrefactor
    push_cast
    by_cases G:g=0
    · simp [G]
    · field_simp [Complex.ofReal_ne_zero.mpr G,show (n:ℂ)≠0 by exact_mod_cast N.ne']
      <;>ring
  rw [E] at H;exact H
theorem additive_ambiguity(n:ℕ)(N:0<n)(m g:ℝ)(j:ℕ)(A:ℍ→ℂ)(z:ℍ):
    (physicalPrefactor n m g*higgs n N z+A z)-
      (physicalPrefactor n m g*confine n N j z+A z)=wall n N m g j z:=by unfold wall;ring
theorem classical_value(n:ℕ)(m g:ℝ):
    ((2*Real.sqrt 2/g^2:ℝ):ℂ)*
      N1StarPotential.W (N1StarD5Potential.chiralMass m)
        (N1StarVacuum.chiral (N1StarD5Potential.chiralMass m) (RankJumpNahm.X n))
        (N1StarVacuum.chiral (N1StarD5Potential.chiralMass m) (RankJumpNahm.Y n))
        (N1StarVacuum.chiral (N1StarD5Potential.chiralMass m) (RankJumpNahm.Z n))=
      ((-m^3*(n:ℝ)*((n:ℝ)^2-1)/(24*g^2):ℝ):ℂ):=by
  rw [N1StarVacuum.critical_value]
  unfold N1StarD5Potential.chiralMass
  push_cast
  by_cases G:g=0
  · simp [G]
  · have S:((Real.sqrt (2:ℝ):ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:(0:ℝ)≤2)
    field_simp [Complex.ofReal_ne_zero.mpr G,show ((Real.sqrt (2:ℝ):ℝ):ℂ)≠0 by exact_mod_cast (by positivity:Real.sqrt (2:ℝ)≠0)]
    ring_nf
    simp [S] <;>ring

#print axioms higgs_first
#print axioms confine_first
#print axioms wall_limit
#print axioms classical_value
end AdS5CFT4.Localization.N1StarQuantumWall
