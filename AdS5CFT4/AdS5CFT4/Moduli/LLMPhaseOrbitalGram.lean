import AdS5CFT4.Moduli.LLMAxisRadialGram
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Complex
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ bare bare_overlap bare_integrable)
open scoped ComplexConjugate

def normScale(k:ℕ):ℂ:=(Real.sqrt (k.factorial:ℝ):ℂ)
lemma normScale_ne(k:ℕ):normScale k≠0:=by unfold normScale;exact_mod_cast (sqrt_pos.mpr (by positivity:(0:ℝ)<k.factorial)).ne'
lemma normScale_sq(k:ℕ):normScale k^2=(k.factorial:ℂ):=by unfold normScale;exact_mod_cast sq_sqrt (by positivity:(0:ℝ)≤k.factorial)
def unitOrbital(k:ℕ)(z:ℂ):ℂ:=z^k/normScale k
def unitPair(i j:ℕ)(z:ℂ):ℂ:=bare i j z/(normScale i*normScale j)
lemma actual_unit_pair(i j:ℕ)(z:ℂ):conj (unitOrbital i z)*unitOrbital j z=unitPair i j z:=by
 unfold unitOrbital unitPair bare normScale
 simp [map_div,Complex.conj_ofReal] <;>ring
lemma unit_pair_integrable(i j:ℕ):Integrable (unitPair i j) μ:=(bare_integrable i j).div_const _
theorem actual_unit_overlap(i j:ℕ):(∫z:ℂ,unitPair i j z ∂μ)=if i=j then 1 else 0:=by
 unfold unitPair
 rw [integral_div,bare_overlap]
 by_cases h:i=j
 · subst j
   simp only [if_true]
   rw [←pow_two,normScale_sq,div_self (by exact_mod_cast Nat.factorial_ne_zero i)]
 · simp [h]

def pairRead(f:ℂ→ℂ)(i j:ℕ):ℂ:=∫z:ℂ,f z*unitPair i j z ∂μ
lemma hol_pair_pointwise(i j m:ℕ)(z:ℂ):z^m*unitPair i j z=bare i (j+m) z/(normScale i*normScale j):=by unfold unitPair bare;rw [pow_add];ring
lemma hol_pair_integrable(i j m:ℕ):Integrable (fun z:ℂ=>z^m*unitPair i j z) μ:=by
 simp_rw [hol_pair_pointwise]
 exact (bare_integrable i (j+m)).div_const _
theorem actual_holomorphic_read(i j m:ℕ):pairRead (fun z=>z^m) i j=(if i=j+m then (i.factorial:ℂ) else 0)/(normScale i*normScale j):=by
 unfold pairRead
 simp_rw [hol_pair_pointwise]
 rw [integral_div,bare_overlap]
lemma actual_radial_cross {i j:ℕ}(ne:i≠j)(f:ℝ→ℂ):pairRead (radialTest f) i j=0:=by
 let u:Fin 2→ℕ:=![i,j]
 have inj:Function.Injective u:=by
  intro a b h
  fin_cases a <;>fin_cases b <;>simp [u,ne,Ne.symm ne] at *
 have G:=radial_gram_offdiag (u:=u) inj f (a:=0) (b:=1) (by decide)
 change (∫z:ℂ,radialTest f z*(bare i j z/(i.factorial:ℂ)) ∂μ)=0 at G
 have E:(∫z:ℂ,radialTest f z*(bare i j z/(i.factorial:ℂ)) ∂μ)=(∫z:ℂ,radialTest f z*bare i j z ∂μ)/(i.factorial:ℂ):=by
  rw [←integral_div]
  apply integral_congr_ae;filter_upwards with z;ring
 rw [E] at G
 have H:=congrArg (fun z:ℂ=>z*(i.factorial:ℂ)) G
 rw [div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero i),zero_mul] at H
 unfold pairRead unitPair
 simp_rw [show ∀z:ℂ,radialTest f z*(bare i j z/(normScale i*normScale j))=(radialTest f z*bare i j z)/(normScale i*normScale j) by intro z;ring]
 rw [integral_div,H,zero_div]
#print axioms actual_unit_overlap
#print axioms actual_holomorphic_read
#print axioms actual_radial_cross
end AdS5CFT4.Moduli.LLM.Probe
