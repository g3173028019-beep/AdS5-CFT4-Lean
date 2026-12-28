import AdS5CFT4.Moduli.LLMPeriodicPoissonMoments
/-! For any integer period k≥1, an initial run of N multiply
spaced levels (0,k,…,k(N−1)) differs from 1/k of the filled
kN sea by at most the actual Poisson discrete variation. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Periodic
open Real Filter Finset
open scoped Topology BigOperators

def residueSea(k N:ℕ)(x:ℝ):ℝ:=∑i∈range N,weight x (k*i)

theorem block_partition(k N:ℕ)(f:ℕ→ℝ):
    (∑i∈range N,∑j∈range k,f (k*i+j))=∑n∈range (k*N),f n:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

theorem adjacent_telescope(x:ℝ)(n j:ℕ):
    |weight x n-weight x (n+j)|≤
     ∑m∈range j,|weight x (n+m+1)-weight x (n+m)|:=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [sum_range_succ]
    calc
      _≤|weight x n-weight x (n+j)|+|weight x (n+j)-weight x (n+j+1)|:=abs_sub_le _ _ _
      _≤_:=by rw [abs_sub_comm (weight x (n+j))];exact add_le_add ih le_rfl

theorem block_bound(x:ℝ)(n k j:ℕ)(J:j≤k):
    |weight x n-weight x (n+j)|≤∑m∈range k,|weight x (n+m+1)-weight x (n+m)|:=
  (adjacent_telescope x n j).trans (sum_le_sum_of_subset_of_nonneg (range_mono J) (fun _ _ _=>abs_nonneg _))

theorem discrepancy(k N:ℕ)(K:0<k)(x:ℝ):
    |residueSea k N x-seaProfile (k*N) x/(k:ℝ)|≤variation x (k*N):=by
  have Kp:0<(k:ℝ):=by exact_mod_cast K
  have E:∑i∈range N,∑j∈range k,(weight x (k*i)-weight x (k*i+j))=
      (k:ℝ)*residueSea k N x-seaProfile (k*N) x:=by
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [←mul_sum,block_partition]
    rfl
  have D:|(k:ℝ)*residueSea k N x-seaProfile (k*N) x|≤(k:ℝ)*variation x (k*N):=by
    rw [←E]
    calc
      _≤∑i∈range N,|∑j∈range k,(weight x (k*i)-weight x (k*i+j))|:=abs_sum_le_sum_abs _ _
      _≤∑i∈range N,∑j∈range k,|weight x (k*i)-weight x (k*i+j)|:=by
        apply sum_le_sum
        intro i hi
        exact abs_sum_le_sum_abs _ _
      _≤∑i∈range N,∑j∈range k,∑m∈range k,|weight x (k*i+m+1)-weight x (k*i+m)|:=by
        apply sum_le_sum;intro i hi
        apply sum_le_sum;intro j hj
        exact block_bound x (k*i) k j (le_of_lt (mem_range.mp hj))
      _=_:=by
        simp only [sum_const,card_range,nsmul_eq_mul]
        rw [←mul_sum,block_partition k N (fun n=>|weight x (n+1)-weight x n|)]
        rfl
  have G:residueSea k N x-seaProfile (k*N) x/(k:ℝ)=
     ((k:ℝ)*residueSea k N x-seaProfile (k*N) x)/(k:ℝ):=by
    field_simp [Kp.ne'] <;>ring
  rw [G,abs_div,abs_of_pos Kp,div_le_iff₀ Kp]
  simpa [mul_comm] using D

theorem residue_bounded{k N:ℕ}(K:0<k){x:ℝ}(X:0≤x):
    0≤residueSea k N x ∧ residueSea k N x≤1:=by
  have S:residueSea k N x=∑n∈(range N).image (fun i=>k*i),weight x n:=by
    rw [residueSea,sum_image]
    intro a ha b hb eq
    exact Nat.eq_of_mul_eq_mul_left K eq
  rw [S]
  exact ⟨sum_nonneg (fun n _=>weights_nonneg X n),by
    rw [←(weights_sum X).tsum_eq]
    exact (weights_sum X).summable.sum_le_tsum _ (fun n _=>weights_nonneg X n)⟩

theorem inverse_sqrt_scale{a:ℝ}(A:0<a):
    Tendsto (fun N:ℕ=>sqrt (a*N)/(a*N)) atTop (𝓝 0):=by
  have E:Tendsto (fun N:ℕ=>a*N) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop A
  have H:=tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp E)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N n
  have P:0<a*(N:ℝ):=mul_pos A (by exact_mod_cast n)
  change (sqrt (a*(N:ℝ)))⁻¹=sqrt (a*(N:ℝ))/(a*(N:ℝ))
  field_simp [(sqrt_pos.mpr P).ne',P.ne']
  rw [sq_sqrt P.le]

theorem residue_limit{k:ℕ}(K:0<k){a:ℝ}(A:0<a)(off:a≠k):
    Tendsto (fun N:ℕ=>residueSea k N (a*N)) atTop (𝓝 (if a<k then 1/(k:ℝ) else 0)):=by
  have Kp:0<(k:ℝ):=by exact_mod_cast K
  have off':a/(k:ℝ)≠1:=by intro E;apply off;exact (div_eq_one_iff_eq Kp.ne').mp E
  have T:Tendsto (fun N:ℕ=>k*N) atTop atTop:=
    tendsto_atTop_atTop_of_monotone (fun i j h=>Nat.mul_le_mul_left k h) (fun i=>⟨i,Nat.le_mul_of_pos_left i K⟩)
  have D:=(sharp_disk_limit (a:=a/(k:ℝ)) (div_pos A Kp) off').comp T
  have E(N:ℕ):(a/(k:ℝ))*((k*N:ℕ):ℝ)=a*N:=by push_cast;field_simp [Kp.ne'] <;>ring
  change Tendsto (fun N:ℕ=>seaProfile (k*N) ((a/(k:ℝ))*((k*N:ℕ):ℝ))) atTop _ at D
  simp only [E] at D
  have J:Tendsto (fun N:ℕ=>seaProfile (k*N) (a*N)/(k:ℝ)) atTop (𝓝 (if a<k then 1/(k:ℝ) else 0)):=by
    have L:=D.div_const (k:ℝ)
    by_cases H:a<(k:ℝ)
    · have S:a/(k:ℝ)<1:=(div_lt_one Kp).mpr H
      simpa [H,S] using L
    · have S:¬a/(k:ℝ)<1:=by rw [div_lt_one Kp];exact H
      simpa [H,S] using L
  have B:Tendsto (fun N:ℕ=>residueSea k N (a*N)-seaProfile (k*N) (a*N)/(k:ℝ)) atTop (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ (inverse_sqrt_scale A)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N n
    exact (discrepancy k N K (a*N)).trans (variation_bound (mul_pos A (by exact_mod_cast n)) (k*N))
  convert B.add J using 1
  · funext N;ring
  · simp

#print axioms discrepancy
#print axioms residue_limit
end AdS5CFT4.Moduli.LLM.Periodic
