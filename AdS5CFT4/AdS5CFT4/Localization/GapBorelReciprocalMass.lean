import AdS5CFT4.Localization.GapBorelMassIteration
/-! # True reciprocal radial moment of the direct Borel generator
The actual t^(-1) measure shifts the monomial degree by one.
The same measured shell integration by parts now supplies
the universal rising factor (1/2)_h. Endpoint integrability is
proved on the entire positive axis; there is no assumption of
the stronger kernel inversion relation.
-/
noncomputable section
open Real MeasureTheory Set Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.GapBorel
open DGWRankMass

def plusMass:ℕ→ℝ
|0=>1
|h+1=>((h:ℝ)+1/2)*plusMass h

theorem shell_recip(n m:ℕ)(N:0 < n){t:ℝ}(T:0 < t):
    shell n m t/t=shell (n-1) m t:=by
  unfold shell
  have E:t^n=t^(n-1)*t:=by rw [←pow_succ];congr 1;omega
  rw [E]
  field_simp [T.ne'] <;>ring

theorem K_recip_int(h n m:ℕ)(N:0 < n)(H:n < m):
    IntegrableOn (fun t:ℝ↦K h n m t/t) (Ioi 0):=by
  apply ((shell_t_int (n-1) m (by omega)).const_mul (boundC h n m)).mono'
    ((K_measurable h n m).div measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  have U:0 < t:=T.out
  rw [Real.norm_eq_abs]
  change |K h n m t/t| ≤ boundC h n m*shell (n-1) m t
  rw [abs_div,abs_of_pos U]
  calc
    _ ≤ (boundC h n m*shell n m t)/t:=div_le_div_of_nonneg_right (K_abs h n m U.le) U.le
    _=boundC h n m*(shell n m t/t):=by ring
    _=_:=by rw [shell_recip n m N U]

theorem K_recip_step(h n m:ℕ)(N:0 < n)(H:n < m):
    (∫t in Ioi (0:ℝ),K (h+1) n m t/t)=
      ((h:ℝ)+n+1/2)*(∫t in Ioi (0:ℝ),K h n m t/t)-
      (m+1:ℝ)*(∫t in Ioi (0:ℝ),K h (n+1) (m+1) t/t):=by
  have E:(fun t:ℝ↦K (h+1) n m t/t)=
    (fun t:ℝ↦((h:ℝ)+n+1/2)*(K h n m t/t)-(m+1:ℝ)*(K h (n+1) (m+1) t/t)):=by
    funext t;rw [K];ring
  rw [E,integral_sub ((K_recip_int h n m N H).const_mul _)
    ((K_recip_int h (n+1) (m+1) (by omega) (by omega)).const_mul _),integral_const_mul,integral_const_mul]

theorem K_recip_mass(h n m:ℕ)(N:0 < n)(H:n < m):
    (∫t in Ioi (0:ℝ),K h n m t/t)=plusMass h*(∫t in Ioi (0:ℝ),shell (n-1) m t):=by
  induction h generalizing n m with
  | zero=>
    rw [plusMass,one_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t T
    exact shell_recip n m N T.out
  | succ h ih=>
    rw [K_recip_step h n m N H,ih n m N H,ih (n+1) (m+1) (by omega) (by omega),plusMass]
    have E:=t_recurrence (n-1) m (by omega)
    have F:((n-1:ℕ):ℝ)+1=(n:ℝ):=by exact_mod_cast (show n-1+1=n by omega)
    rw [F,show n-1+1=n by omega] at E
    simp only [Nat.add_sub_cancel]
    linear_combination plusMass h*E

theorem D_recip_int(h:ℕ):IntegrableOn (fun t:ℝ↦D h t/t) (Ioi 0):=by
  have A:=K_recip_int h 1 3 (by decide) (by decide)
  have B:=K_recip_int h 2 3 (by decide) (by decide)
  apply (A.sub B).congr
  filter_upwards with t
  change K h 1 3 t/t-K h 2 3 t/t=D h t/t
  unfold D
  ring

def baseR(t:ℝ):ℝ:=(1-t)/(1+t)^4
def primR(t:ℝ):ℝ:= -(2/3)*(invShift t)^3+1/2*(invShift t)^2

theorem R_base{t:ℝ}(T:0 < t):D 0 t/t=baseR t:=by
  unfold D K baseR
  field_simp [T.ne',show 1+t≠0 by positivity] <;>ring

theorem primR_deriv{t:ℝ}(T:0 ≤ t):HasDerivAt primR (baseR t) t:=by
  let A:=inv_D t T
  apply ((((A.pow 3).const_mul (-(2/3))).add ((A.pow 2).const_mul (1/2)))).congr_deriv
  unfold invShift baseR
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [show 1+t≠0 by positivity] <;>ring

theorem massR:(∫t in Ioi (0:ℝ),D 0 t/t)=1/6:=by
  have E:(∫t in Ioi (0:ℝ),D 0 t/t)=∫t in Ioi (0:ℝ),baseR t:=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t T
    exact R_base T.out
  have I:IntegrableOn baseR (Ioi 0):=by
    apply (D_recip_int 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact R_base T.out
  have H:Tendsto primR atTop (𝓝 0):=by
    unfold primR
    have L:=(((inv_decay.pow 3).const_mul (-(2/3))).add ((inv_decay.pow 2).const_mul (1/2)))
    simpa only [zero_pow (by decide:(3:ℕ)≠0),zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] using L
  rw [E,integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun t T↦primR_deriv T.out) I H]
  norm_num [primR,invShift]

theorem D_recip_mass(h:ℕ):(∫t in Ioi (0:ℝ),D h t/t)=plusMass h/6:=by
  have E(k:ℕ):(∫t in Ioi (0:ℝ),D k t/t)=
      (∫t in Ioi (0:ℝ),K k 1 3 t/t)-(∫t in Ioi (0:ℝ),K k 2 3 t/t):=by
    rw [show (fun t:ℝ↦D k t/t)=(fun t:ℝ↦K k 1 3 t/t-K k 2 3 t/t) by funext t;unfold D;ring]
    exact integral_sub (K_recip_int k 1 3 (by decide) (by decide))
      (K_recip_int k 2 3 (by decide) (by decide))
  have M:=massR
  rw [E,K_recip_mass h 1 3 (by decide) (by decide),K_recip_mass h 2 3 (by decide) (by decide),←mul_sub]
  rw [E,K_recip_mass 0 1 3 (by decide) (by decide),K_recip_mass 0 2 3 (by decide) (by decide)] at M
  simp only [plusMass,one_mul] at M
  rw [M]
  ring

theorem generated_recip_mass_iter(n:ℕ):
    (∫t in Ioi (0:ℝ),generatedB n t/t)=1/4*(∑h∈indices n,c n h*plusMass h):=by
  have E:(fun t:ℝ↦generatedB n t/t)=(fun t:ℝ↦3/2*(∑h∈indices n,c n h*(D h t/t))) :=by
    funext t
    unfold generatedB
    simp only [div_eq_mul_inv,mul_assoc,sum_mul,mul_sum]
  rw [E,integral_const_mul,integral_finsetSum _ (fun h _↦(D_recip_int h).const_mul _)]
  simp_rw [integral_const_mul,D_recip_mass]
  have L:(∑h∈indices n,c n h*(plusMass h/6))=(∑h∈indices n,c n h*plusMass h)/6:=by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro h _
    ring
  rw [L]
  ring

theorem generated_recip_L1(n:ℕ):IntegrableOn (fun t:ℝ↦generatedB n t/t) (Ioi 0):=by
  have E:(fun t:ℝ↦generatedB n t/t)=(fun t:ℝ↦3/2*(∑h∈indices n,c n h*(D h t/t))) :=by
    funext t
    unfold generatedB
    simp only [div_eq_mul_inv,mul_assoc,sum_mul,mul_sum]
  rw [E]
  exact (integrable_finsetSum _ (fun h _↦(D_recip_int h).const_mul _)).const_mul _
#print axioms generated_recip_mass_iter
#print axioms generated_recip_L1
end AdS5CFT4.Localization.GapBorel
