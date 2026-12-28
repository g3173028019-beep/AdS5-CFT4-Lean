import AdS5CFT4.Perturbative.HelicalTraceWords
/-! # Iterated color/length limit of the actual matrix-trace spectral symbol

The transfer used in the ket is the planar XXX operator on the words.
The bra and ket themselves are evaluated by the **actual finite-rank
two-matrix Gaussian inner product** before taking the planar limit.
We claim neither a finite-N integrable gauge transfer nor joint validity
if the color rank and operator length diverge at arbitrary relative rates. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer.TraceWords
open Complex Finset XXX CircularCurve MagnonRep Texture Filter Projection
open AdS5CFT4.Protected AdS4CFT3.M2AllRankTraceGram BargmannTransport
open scoped Topology BigOperators ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def acted (h:ℕ) (m:ℤ) (u:ℂ) (s:Finset (Fin (L h))):ℂ:=
  ∑t,packet h m t*transfer u (L h) (word (L h) s) (word (L h) t)
theorem reindex_row (n:ℕ) (f:Row n→ℂ):(∑x,f x)=∑s,f (word n s):=((word n).sum_comp f).symm
theorem matrix_element (h:ℕ) (m:ℤ) (u:ℂ):
    (∑s,conj (packet h m s)*acted h m u s)=HelicalTransfer.projected (seq (θ h m)) u 0 (L h) (h+1):=by
  simp only [acted,Finset.mul_sum,HelicalTransfer.projected,reindex_row,number_word]
  apply Finset.sum_congr rfl;intro s _;apply Finset.sum_congr rfl;intro t _
  by_cases S:s.card=h+1 <;>by_cases T:t.card=h+1 <;>simp [packet,S,T,mul_assoc]
theorem residue (h:ℕ) (m:ℤ):
    (∑s,conj (packet h m s)*packet h m s)=((L h).choose (h+1):ℂ)*(1/2:ℂ)^(L h):=by
  rw [←norm_projection (θ h m) 0 (L h) (h+1),reindex_row]
  apply Finset.sum_congr rfl;intro s _
  by_cases S:s.card=h+1 <;>simp [packet,number_word,S]
def ratio (h:ℕ) (m:ℤ) (u:ℂ) (N:ℕ):ℂ:=
  let τ:=finRotate (L h);let p:=colorPacket N τ (packet h m)
  Gaussian.inner p (colorPacket N τ (acted h m u))/Gaussian.inner p p
theorem wave_number (h:ℕ) (m:ℤ):θ h m=2*Real.pi*m/(length h:ℝ):=by
  unfold θ length;push_cast;field_simp [show (h:ℝ)+1≠0 by positivity] <;>ring
theorem fixed_rank_limit (h:ℕ) (m:ℤ) (u:ℂ):
    Tendsto (ratio h m u) atTop
      (𝓝 (HelicalTransfer.projected (seq (θ h m)) u 0 (L h) (h+1)/(((L h).choose (h+1):ℂ)*(1/2:ℂ)^(L h)))):=by
  let τ:=finRotate (L h);let p:=packet h m
  have num:=leading_bra τ p (acted h m u) (cyclic h m)
  have den:=leading_bra τ p p (cyclic h m)
  change Tendsto _ _ (𝓝 ((Planar.leadingCount τ τ:ℂ)*∑s,conj (packet h m s)*acted h m u s)) at num
  change Tendsto _ _ (𝓝 ((Planar.leadingCount τ τ:ℂ)*∑s,conj (packet h m s)*packet h m s)) at den
  rw [matrix_element] at num;rw [residue] at den
  have c:(Planar.leadingCount τ τ:ℂ)≠0:=by exact_mod_cast (self_count_positive τ).ne'
  have p0:((L h).choose (h+1):ℂ)≠0:=by exact_mod_cast (Nat.choose_pos (show h+1≤L h by unfold L;omega)).ne'
  have D:=num.div den (mul_ne_zero c (mul_ne_zero p0 (pow_ne_zero _ (by norm_num))))
  rw [mul_div_mul_left _ _ c] at D;apply D.congr'
  filter_upwards [eventually_ge_atTop 1] with N H
  exact div_div_div_cancel_right₀ (pow_ne_zero (L h) (by exact_mod_cast (show N≠0 by omega):(N:ℂ)≠0)) _ _
def measured (b:ℝ) (m:ℤ) (h N:ℕ):ℂ:=
  (scale (b/(length h:ℝ)))^(length h)*ratio h m (rapidity (b/(length h:ℝ))) N
theorem actual_planar (b:ℝ) (m:ℤ) (h:ℕ):Tendsto (measured b m h) atTop (𝓝 (micro b m h)):=by
  have H:length h=L h:=by unfold length L;omega
  have J:=(fixed_rank_limit h m (rapidity (b/(length h:ℝ)))).const_mul ((scale (b/(length h:ℝ)))^(length h))
  unfold TraceWords.measured Projection.micro Projection.obs
  simpa only [←H,wave_number] using J
theorem matrix_string_limit {b:ℝ} (B:0<b) (m:ℤ):
    let c:ℂ:=2*Real.cos (energy b (2*Real.pi*m))
    (∀h,Tendsto (measured b m h) atTop (𝓝 (micro b m h))) ∧
    Tendsto (micro b m) atTop (𝓝 c) ∧
    Tendsto (fun w:ℝ=>phase (quasi w m ((2*Real.pi/b)*w))+phase (-quasi w m ((2*Real.pi/b)*w))) atTop (𝓝 c):=
  ⟨actual_planar b m,(physical_class_function B m)⟩
end AdS5CFT4.Perturbative.HelicalTransfer.TraceWords
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.TraceWords.matrix_string_limit
