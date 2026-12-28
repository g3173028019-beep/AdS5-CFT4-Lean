import AdS5CFT4.Localization.ChiralOccupationHook
import AdS5CFT4.Localization.ChiralFermiNorm
/-! # Exact original norm of every injective occupied Hermite wave
The same original Gaussian eigenvalue measure gives a strictly
positive norm equal to the factorial-product ratio, including
coincident eigenvalues where all Slater rows coincide. Normalize
the actual one-body mixed readout, not just formal characters.
-/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix
namespace AdS5CFT4.Localization.ChiralArbitrary
open ChiralSlater ChiralFermiEdge ChiralFermiNorm

def measuredNorm{N:ℕ}(a:Fin N→ℕ):ℝ:=
  (∫x:cartan N,(localWave a x)^2 ∂weylMeasure N)/partition N
def factorialProduct{N:ℕ}(a:Fin N→ℕ):ℝ:=∏i:Fin N,((a i).factorial:ℝ)

theorem norm_density{N:ℕ}(a:Fin N→ℕ)(x:cartan N):
    weylWeight x*(localWave a x)^2=S (wave a) x*S (wave a) x:=by
  rw [pow_two,←mul_assoc,density]
  by_cases H:S (ground N) x=0
  · simp [H,collision x H (wave a)]
  unfold localWave
  field_simp

theorem norm_integrable{N:ℕ}(a:Fin N→ℕ):
    Integrable (fun x:cartan N↦(localWave a x)^2) (weylMeasure N):=by
  have W:Measurable (weylWeight (N:=N)):=by
    simp_rw [show (weylWeight : cartan N→ℝ)=(fun x↦(∏i:Fin N,∏k∈Finset.Ioi i,(x k-x i))^2) from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan N↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)]
  apply (int_product (wave a) (wave a) (fun i l↦orbit_int (a i) (a l))).congr
  exact Filter.Eventually.of_forall (fun x↦by
    simp only [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _),smul_eq_mul]
    exact (norm_density a x).symm)
theorem norm_gram{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a):
    G (wave a) (wave a)=Matrix.diagonal (fun i↦((a i).factorial:ℝ)):=by
  ext i j
  rw [hermite_G,Matrix.diagonal_apply]
  by_cases H:i=j
  · subst j;simp
  · simp [H,show a i≠a j from fun e↦H (A e)]
theorem measured_norm_exact{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a):
    measuredNorm a=factorialProduct a/normProduct N:=by
  unfold measuredNorm
  rw [integral_weylMeasure]
  simp_rw [norm_density]
  rw [contract (wave a) (wave a) (fun i l↦orbit_int (a i) (a l)),norm_gram a A,Matrix.det_diagonal,partition_exact]
  unfold factorialProduct
  field_simp [(normProduct_pos N).ne',Nat.factorial_ne_zero]

theorem measured_norm_pos{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a):
    0 < measuredNorm a:=by
  rw [measured_norm_exact a A]
  apply div_pos _ (normProduct_pos N)
  unfold factorialProduct
  exact prod_pos (fun i _↦by exact_mod_cast Nat.factorial_pos (a i))

theorem factorialProduct_permute{N:ℕ}(a:Fin N→ℕ)(p:Equiv.Perm (Fin N)):
    factorialProduct (a ∘ p)=factorialProduct a:=Equiv.prod_comp p (fun i↦((a i).factorial:ℝ))

theorem norm_single_hook{N:ℕ}(p:Equiv.Perm (Fin N))(j:Fin N)(J:ℕ)(H:N≤j.val+J):
    measuredNorm (level j J ∘ p)=rising j J:=by
  have A:Function.Injective (level j J ∘ p):=(distinct j H).comp p.injective
  rw [measured_norm_exact _ A,factorialProduct_permute]
  unfold factorialProduct rising normProduct
  rw [←prod_erase_mul univ (fun i:Fin N↦((level j J i).factorial:ℝ)) (mem_univ j),
      ←prod_erase_mul univ (fun i:Fin N↦(i.val.factorial:ℝ)) (mem_univ j)]
  have E:(∏i∈univ.erase j,((level j J i).factorial:ℝ))=∏i∈univ.erase j,(i.val.factorial:ℝ):=by
    apply prod_congr rfl
    intro i hi
    simp [level,(mem_erase.mp hi).1]
  rw [E]
  simp [level]
  have P:0 < (∏i∈univ.erase j,(i.val.factorial:ℝ)):=prod_pos (fun i _↦by exact_mod_cast Nat.factorial_pos i.val)
  field_simp [P.ne',Nat.factorial_ne_zero]
def unitMixed{N:ℕ}(a:Fin N→ℕ)(t:ℝ):ℝ:=mixed a t/((N:ℝ)*sqrt (measuredNorm a))
theorem normalized_hook{N:ℕ}(p:Equiv.Perm (Fin N))(j:Fin N)(J:ℕ)(H:N≤j.val+J)(t:ℝ):
    unitMixed (level j J ∘ p) t=
      eps p*exp (t^2/2)*t^J*ChiralExcitedGram.assoc j J (t^2)/((N:ℝ)*sqrt (rising j J)):=by
  unfold unitMixed
  rw [actual_single_hook p j J H t,norm_single_hook p j J H]
theorem normalized_nonhook{N:ℕ}(a:Fin N→ℕ){i j:Fin N}(NE:i≠j)
    (H:N≤a i)(J:N≤a j)(t:ℝ):unitMixed a t=0:=by
  rw [unitMixed,two_high_mixed_zero a NE H J t,zero_div]
#print axioms measured_norm_exact
#print axioms measured_norm_pos
#print axioms normalized_hook
end AdS5CFT4.Localization.ChiralArbitrary
