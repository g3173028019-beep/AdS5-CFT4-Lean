import AdS5CFT4.Localization.SphereU1HeatSpectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.Tannery
/-! # Actual finite Haar sewing of the compact Abelian heat-character kernels
Three regions are sewn across two oriented circular holonomies. We
integrate the literal finite Fourier kernels against the two
external Wilson characters of charges −m,−n; exact circle Haar
orthogonality enforces face labels (k+m+n,k+n,k). The remaining
convergent integer sum is the independent heat spectrum in
SphereU1HeatSpectrum. Finite truncation is removed using domination,
not an unlicensed interchange of conditional infinite integrals.
-/
open Real Complex Set MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SphereU1Sewing
open SphereU1HeatSpectrum
def char(k:ℤ)(t:ℝ):ℂ:=Complex.exp ((k:ℂ)*I*(t:ℂ))
def avg(f:ℝ→ℂ):ℂ:=(∫t in (0:ℝ)..2*π,f t)/(2*π)
theorem char_cont(k:ℤ):Continuous (char k):=by unfold char;fun_prop
theorem character_avg(k:ℤ):avg (char k)=if k=0 then 1 else 0:=by
  by_cases H:k=0
  · subst k;unfold avg char
    simp [intervalIntegral.integral_const,Complex.real_smul,pi_ne_zero]
  · have K:(k:ℂ)*I≠0:=mul_ne_zero (by exact_mod_cast H) I_ne_zero
    unfold avg char
    rw [if_neg H,integral_exp_mul_complex K]
    have E:Complex.exp ((k:ℂ)*I*(2*π:ℝ))=1:=by
      rw [show (k:ℂ)*I*(2*π:ℝ)=(k:ℂ)*(2*π*I) by push_cast;ring,exp_int_mul_two_pi_mul_I]
    push_cast at E ⊢
    rw [E]
    simp
theorem avg_const_mul(c:ℂ)(f:ℝ→ℂ):avg (fun t ↦c*f t)=c*avg f:=by unfold avg;rw [intervalIntegral.integral_const_mul];ring
theorem avg_sum {J:Type*}(s:Finset J)(f:J→ℝ→ℂ)(F:∀j∈s,Continuous (f j)):
    avg (fun t ↦∑j∈s,f j t)=∑j∈s,avg (f j):=by
  unfold avg
  rw [intervalIntegral.integral_finsetSum (fun j hj ↦(F j hj).intervalIntegrable _ _),Finset.sum_div]
def faceWeight(g A:ℝ)(k:ℤ):ℝ:=Real.exp (-(g/2)*A*(k:ℝ)^2)
def faceKernel(s:Finset ℤ)(g A t:ℝ):ℂ:=∑k∈s,(faceWeight g A k:ℂ)*char k t
def raw(g A B C:ℝ)(m n i j k:ℤ)(s t:ℝ):ℂ:=
   (faceWeight g A i:ℂ)*(faceWeight g B j:ℂ)*(faceWeight g C k:ℂ)*
     char i s*char j (t-s)*char k (-t)*char (-m) s*char (-n) t
def coeff(g A B C:ℝ)(i j k:ℤ):ℂ:=((faceWeight g A i*faceWeight g B j*faceWeight g C k:ℝ):ℂ)
theorem phase_split(g A B C:ℝ)(m n i j k:ℤ)(s t:ℝ):
    raw g A B C m n i j k s t=coeff g A B C i j k*char (i-j-m) s*char (j-k-n) t:=by
  have E:char i s*char j (t-s)*char k (-t)*char (-m) s*char (-n) t=
       char (i-j-m) s*char (j-k-n) t:=by
    unfold char
    simp only [←Complex.exp_add]
    congr 1;push_cast;ring
  calc
    _=coeff g A B C i j k*(char i s*char j (t-s)*char k (-t)*char (-m) s*char (-n) t):=by unfold raw coeff;push_cast;ring
    _=_:=by rw [E];ring
theorem product_expansion(s:Finset ℤ)(g A B C:ℝ)(m n:ℤ)(x y:ℝ):
    faceKernel s g A x*faceKernel s g B (y-x)*faceKernel s g C (-y)*char (-m) x*char (-n) y=
      ∑i∈s,∑j∈s,∑k∈s,raw g A B C m n i j k x y:=by
  calc
    _=∑k∈s,∑j∈s,∑i∈s,raw g A B C m n i j k x y:=by
      unfold faceKernel raw
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply sum_congr rfl;intro k _
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro i _
      ring
    _=∑k∈s,∑i∈s,∑j∈s,raw g A B C m n i j k x y:=by
      apply sum_congr rfl;intro k _;rw [Finset.sum_comm]
    _=∑i∈s,∑k∈s,∑j∈s,raw g A B C m n i j k x y:=Finset.sum_comm
    _=_:=by apply sum_congr rfl;intro i _;rw [Finset.sum_comm]
def sewn(s:Finset ℤ)(g A B C:ℝ)(m n:ℤ):ℂ:=avg (fun y ↦avg (fun x ↦
  faceKernel s g A x*faceKernel s g B (y-x)*faceKernel s g C (-y)*char (-m) x*char (-n) y))
def delta(k:ℤ):ℂ:=if k=0 then 1 else 0
theorem actual_inner(s:Finset ℤ)(g A B C y:ℝ)(m n:ℤ):
    avg (fun x ↦faceKernel s g A x*faceKernel s g B (y-x)*faceKernel s g C (-y)*char (-m) x*char (-n) y)=
      ∑i∈s,∑j∈s,∑k∈s,coeff g A B C i j k*char (j-k-n) y*delta (i-j-m):=by
  simp_rw [product_expansion,phase_split]
  have E(i j k:ℤ):Continuous (fun x ↦coeff g A B C i j k*char (i-j-m) x*char (j-k-n) y):=by
    exact ((char_cont _).const_mul _).mul_const _
  rw [avg_sum s _ (fun i _ ↦continuous_finsetSum _ (fun j _ ↦continuous_finsetSum _ (fun k _ ↦E i j k)))]
  apply sum_congr rfl;intro i _
  rw [avg_sum s _ (fun j _ ↦continuous_finsetSum _ (fun k _ ↦E i j k))]
  apply sum_congr rfl;intro j _
  rw [avg_sum s _ (fun k _ ↦E i j k)]
  apply sum_congr rfl;intro k _
  have F:(fun x ↦coeff g A B C i j k*char (i-j-m) x*char (j-k-n) y)=
     (fun x ↦(coeff g A B C i j k*char (j-k-n) y)*char (i-j-m) x):=by ext x;ring
  rw [F,avg_const_mul,character_avg];rfl
theorem finite_selection(s:Finset ℤ)(g A B C:ℝ)(m n:ℤ):
    sewn s g A B C m n=∑i∈s,∑j∈s,∑k∈s,coeff g A B C i j k*delta (i-j-m)*delta (j-k-n):=by
  unfold sewn
  simp_rw [actual_inner]
  have E(i j k:ℤ):Continuous (fun y ↦coeff g A B C i j k*char (j-k-n) y*delta (i-j-m)):=
    ((char_cont _).const_mul _).mul_const _
  rw [avg_sum s _ (fun i _ ↦continuous_finsetSum _ (fun j _ ↦continuous_finsetSum _ (fun k _ ↦E i j k)))]
  apply sum_congr rfl;intro i _
  rw [avg_sum s _ (fun j _ ↦continuous_finsetSum _ (fun k _ ↦E i j k))]
  apply sum_congr rfl;intro j _
  rw [avg_sum s _ (fun k _ ↦E i j k)]
  apply sum_congr rfl;intro k _
  have F:(fun y ↦coeff g A B C i j k*char (j-k-n) y*delta (i-j-m))=
    (fun y ↦(coeff g A B C i j k*delta (i-j-m))*char (j-k-n) y):=by ext y;ring
  rw [F,avg_const_mul,character_avg];rfl
theorem coeff_weight(g A B C:ℝ)(m n k:ℤ):coeff g A B C (k+n+m) (k+n) k=(weight g A B C m n k:ℂ):=by
  unfold coeff faceWeight weight energy
  rw [←Real.exp_add,←Real.exp_add]
  congr 2
  push_cast
  ring
theorem delta_constraint (i j k m n:ℤ):
    delta (i-j-m)*delta (j-k-n)=if i=j+m ∧ j=k+n then 1 else 0:=by
  unfold delta
  have E:(i-j-m=0)↔i=j+m:=by omega
  have F:(j-k-n=0)↔j=k+n:=by omega
  simp only [E,F]
  by_cases H:i=j+m <;> by_cases J:j=k+n <;>simp [H,J]
theorem finite_filtered(s:Finset ℤ)(g A B C:ℝ)(m n:ℤ):
    sewn s g A B C m n=∑k∈s,if k+n∈s ∧ k+n+m∈s then (weight g A B C m n k:ℂ) else 0:=by
  rw [finite_selection]
  have E:(∑i∈s,∑j∈s,∑k∈s,coeff g A B C i j k*delta (i-j-m)*delta (j-k-n))=
      ∑k∈s,∑j∈s,∑i∈s,coeff g A B C i j k*delta (i-j-m)*delta (j-k-n):=by
    calc
      _=∑i∈s,∑k∈s,∑j∈s,coeff g A B C i j k*delta (i-j-m)*delta (j-k-n):=by
        apply sum_congr rfl;intro i _;rw [Finset.sum_comm]
      _=∑k∈s,∑i∈s,∑j∈s,coeff g A B C i j k*delta (i-j-m)*delta (j-k-n):=Finset.sum_comm
      _=_:=by apply sum_congr rfl;intro k _;rw [Finset.sum_comm]
  rw [E]
  apply sum_congr rfl;intro k _
  simp_rw [mul_assoc,delta_constraint,mul_ite,mul_one,mul_zero]
  have I(j:ℤ):(∑i∈s,if i=j+m ∧ j=k+n then coeff g A B C i j k else 0)=
      if j=k+n then (if j+m∈s then coeff g A B C (j+m) j k else 0) else 0:=by
    by_cases H:j=k+n
    · simp [H,Finset.sum_ite_eq']
    · simp [H]
  simp_rw [I]
  rw [Finset.sum_ite_eq']
  by_cases H:k+n∈s <;>by_cases J:k+n+m∈s <;>simp [H,J,coeff_weight]
def cutoff(M:ℕ):Finset ℤ:=Icc (-(M:ℤ)) (M:ℤ)
def clip(g A B C:ℝ)(m n:ℤ)(M:ℕ)(k:ℤ):ℝ:=
    if k∈cutoff M ∧ k+n∈cutoff M ∧ k+n+m∈cutoff M then weight g A B C m n k else 0
theorem clip_limit(g A B C:ℝ)(m n k:ℤ):
    Tendsto (fun M:ℕ ↦clip g A B C m n M k) atTop (𝓝 (weight g A B C m n k)):=by
  obtain ⟨M,HM⟩:=exists_nat_ge (|k|+|k+n|+|k+n+m|)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop M] with N P
  have B:(|k|+|k+n|+|k+n+m|:ℤ)≤(N:ℤ):=HM.trans (by exact_mod_cast P)
  have K:|k|≤(N:ℤ):=by linarith [abs_nonneg (k+n),abs_nonneg (k+n+m)]
  have L:|k+n|≤(N:ℤ):=by linarith [abs_nonneg k,abs_nonneg (k+n+m)]
  have Q:|k+n+m|≤(N:ℤ):=by linarith [abs_nonneg k,abs_nonneg (k+n)]
  have E:k∈cutoff N:=Finset.mem_Icc.mpr (abs_le.mp K)
  have F:k+n∈cutoff N:=Finset.mem_Icc.mpr (abs_le.mp L)
  have G:k+n+m∈cutoff N:=Finset.mem_Icc.mpr (abs_le.mp Q)
  simp [clip,E,F,G]
theorem clip_sum(g A B C:ℝ)(m n:ℤ)(M:ℕ):
    ((∑'k:ℤ,clip g A B C m n M k):ℂ)=sewn (cutoff M) g A B C m n:=by
  rw [tsum_eq_sum (s:=cutoff M) (fun k H ↦by simp [clip,H]),finite_filtered]
  apply sum_congr rfl;intro k K
  by_cases H:k+n∈cutoff M <;>by_cases J:k+n+m∈cutoff M <;>simp [clip,K,H,J]
theorem sewn_limit {g A B C:ℝ}(G:0<g)(A0:0≤A)(B0:0≤B)(C0:0<C)(m n:ℤ):
    Tendsto (fun M:ℕ ↦sewn (cutoff M) g A B C m n) atTop (𝓝 ((heatSum g A B C m n):ℂ)):=by
  have H:Tendsto (fun M ↦∑'k:ℤ,clip g A B C m n M k) atTop (𝓝 (heatSum g A B C m n)):=by
    unfold heatSum
    apply tendsto_tsum_of_dominated_convergence (summable_weight G A0 B0 C0 m n) (clip_limit g A B C m n)
    apply Eventually.of_forall
    intro M k
    unfold clip
    split_ifs <;>simp [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le,weight] <;>positivity
  have Q:=Complex.continuous_ofReal.continuousAt.tendsto.comp H
  apply Q.congr'
  filter_upwards with M
  change Complex.ofReal (∑' k:ℤ,clip g A B C m n M k)=_
  rw [Complex.ofReal_tsum]
  exact clip_sum g A B C m n M
#print axioms character_avg
#print axioms finite_selection
#print axioms finite_filtered
#print axioms sewn_limit
end AdS5CFT4.Localization.SphereU1Sewing
