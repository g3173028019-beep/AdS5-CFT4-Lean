import AdS5CFT4.Perturbative.SL2CircularBranch
/-! # Actual fixed S/J circular-string large-charge coefficient

Compare E−S−J before expanding: with x=ω/w and y=κ/w, the two
differences w²(y−1) and w²(y−x) are exact rational identities. This
controls the common large charges without subtracting divergent
asymptotic series. The full radial branch was independently constructed.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2Circular
open Real Filter
open scoped Topology

def yRatio (u k m w x : ℝ) := freq u k m w x/w

theorem ratio_square (u k m w x : ℝ) (hu : 0≤u) (hw : 0<w) (hx : 1≤x) :
    yRatio u k m w x^2=1+(m^2+2*k^2*u/x)/w^2 := by
  have A : 0≤2*k^2*u/x := div_nonneg (by positivity) (by linarith)
  unfold yRatio freq
  rw [div_pow,Real.sq_sqrt (by positivity)]
  field_simp [hw.ne'] <;> ring

theorem ratio_bounds (u k m w x : ℝ) (hu : 0≤u) (hw : 0<w) (hx : 1≤x)
    (he : radialEq u k m w x=0) :
    1≤yRatio u k m w x ∧ yRatio u k m w x≤x := by
  have Y:=ratio_square u k m w x hu hw hx
  have P : 0<yRatio u k m w x := div_pos (freq_pos u k m w x hu hw hx) hw
  have A : 0≤(m^2+2*k^2*u/x)/w^2 := div_nonneg
    (add_nonneg (sq_nonneg m) (div_nonneg (by positivity) (by linarith))) (sq_nonneg w)
  have E:=omega_constraint u k m w x hu hw hx he
  have F : yRatio u k m w x^2=x^2-k^2/w^2 := by
    unfold yRatio
    field_simp [hw.ne']
    nlinarith
  constructor
  · apply (sq_le_sq₀ (show (0:ℝ)≤1 by norm_num) P.le).mp
    nlinarith
  · apply (sq_le_sq₀ P.le (by linarith : 0≤x)).mp
    linarith [div_nonneg (sq_nonneg k) (sq_nonneg w)]

theorem difference_exact (u k m w x : ℝ) (hu : 0≤u) (hw : 0<w) (hx : 1≤x)
    (he : radialEq u k m w x=0) :
    w^2*(yRatio u k m w x-1)=(m^2+2*k^2*u/x)/(yRatio u k m w x+1) ∧
    w^2*(yRatio u k m w x-x)=-k^2/(yRatio u k m w x+x) := by
  have Y:=ratio_square u k m w x hu hw hx
  have B:=ratio_bounds u k m w x hu hw hx he
  have F : yRatio u k m w x^2=x^2-k^2/w^2 := by
    unfold yRatio
    field_simp [hw.ne']
    nlinarith [omega_constraint u k m w x hu hw hx he]
  constructor
  · apply (eq_div_iff (show yRatio u k m w x+1≠0 by linarith [B.1])).mpr
    have H := congrArg (fun z : ℝ=>w^2*z) Y
    have W : w^2*((m^2+2*k^2*u/x)/w^2)=m^2+2*k^2*u/x  := by field_simp [hw.ne']
    rw [mul_add,W] at H
    nlinarith
  · apply (eq_div_iff (show yRatio u k m w x+x≠0 by linarith [B.1])).mpr
    have H := congrArg (fun z : ℝ=>w^2*z) F
    have W : w^2*(k^2/w^2)=k^2  := by field_simp [hw.ne']
    rw [mul_sub,W] at H
    nlinarith

theorem actual_scaled_energy (T u k m w x : ℝ) (hT : 0<T) (hu : 0≤u)
    (hw : 0<w) (hx : 1≤x) (he : radialEq u k m w x=0) :
    charge T w*(energy T (radius u x) (freq u k m w x)-
      spin T (radius u x) (w*x)-charge T w)/T^2 =
      (m^2+2*k^2*u/x)/(yRatio u k m w x+1)-
        u*k^2/(x*(yRatio u k m w x+x)) := by
  have R:=actual_radius u x hu hx
  have hn : x≠0 := by linarith
  have B:=ratio_bounds u k m w x hu hw hx he
  have H:=difference_exact u k m w x hu hw hx he
  calc
    _ = w^2*(yRatio u k m w x-1)+u*(w^2*(yRatio u k m w x-x))/x := by
      unfold energy spin charge yRatio
      rw [cosh_sq,R]
      field_simp [hT.ne',hw.ne',hn] <;> ring
    _ = _ := by
      rw [H.1,H.2]
      field_simp [hn,show yRatio u k m w x+x≠0 by linarith [B.1],
        show yRatio u k m w x+1≠0 by linarith [B.1]] <;> ring

def largeW (n : ℕ) : ℝ := (n:ℝ)+1

theorem branch_family (u k m : ℝ) (hu : 0≤u) :
    ∃ x : ℕ→ℝ,∀ n,1≤x n ∧ x n≤1+excessBound u k m (largeW n) ∧
      radialEq u k m (largeW n) (x n)=0 := by
  have H (n : ℕ) := radial_exists u k m (largeW n) hu (by unfold largeW;positivity)
  choose x hx using H
  exact ⟨x,hx⟩

theorem true_circular_limit (T u k m : ℝ) (hT : 0<T) (hu : 0≤u)
    (hm : k*u+m=0) (x : ℕ→ℝ)
    (h : ∀ n,1≤x n ∧ x n≤1+excessBound u k m (largeW n) ∧
      radialEq u k m (largeW n) (x n)=0) :
    Tendsto (fun n=>charge T (largeW n)*
      (energy T (radius u (x n)) (freq u k m (largeW n) (x n))-
        spin T (radius u (x n)) (largeW n*x n)-charge T (largeW n))/T^2)
      atTop (𝓝 (k^2*u*(1+u)/2)) := by
  have iw : Tendsto (fun n=>1/largeW n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have e : Tendsto (fun n=>1+excessBound u k m (largeW n)) atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x:=(1:ℝ))).add ((iw.pow 2).const_mul (m^2+k^2+2*k^2*u)) using 1
    · funext n;unfold excessBound;ring
    · ring
  have X : Tendsto x atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    · exact Filter.Eventually.of_forall fun n=>(h n).1
    · exact Filter.Eventually.of_forall fun n=>(h n).2.1
  let y : ℕ→ℝ := fun n=>yRatio u k m (largeW n) (x n)
  have Y : Tendsto y atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds X
    · exact Filter.Eventually.of_forall fun n=>(ratio_bounds u k m _ _ hu (by unfold largeW;positivity) (h n).1 (h n).2.2).1
    · exact Filter.Eventually.of_forall fun n=>(ratio_bounds u k m _ _ hu (by unfold largeW;positivity) (h n).1 (h n).2.2).2
  have F:=((tendsto_const_nhds (x:=m^2)).add
      ((tendsto_const_nhds (x:=2*k^2*u)).div X (by norm_num))).div
      (Y.add tendsto_const_nhds) (by norm_num : (1:ℝ)+1≠0)
  have G:=(tendsto_const_nhds (x:=u*k^2)).div
    (X.mul (Y.add X)) (by norm_num : (1:ℝ)*(1+1)≠0)
  have A : Tendsto (fun n=>(m^2+2*k^2*u/x n)/(y n+1)-u*k^2/(x n*(y n+x n)))
      atTop (𝓝 (k^2*u*(1+u)/2)) := by
    convert F.sub G using 1
    rw [show m=-(k*u) by linarith]
    ring
  simp_rw [fun n=>actual_scaled_energy T u k m _ _ hT hu (by unfold largeW;positivity) (h n).1 (h n).2.2]
  exact A

/-- Integer k,m windings close the actual ambient AdS and sphere
embeddings, not merely the local Virasoro formula. -/
theorem actual_closed_seam (t ρ φ ψ σ : ℝ) (k m : ℤ) (n : Penrose.Four) :
    Penrose.globalPoint t ρ (circle (φ+k*(σ+2*π)))=
        Penrose.globalPoint t ρ (circle (φ+k*σ)) ∧
    Penrose.spherePoint (ψ+m*(σ+2*π)) 0 n=
        Penrose.spherePoint (ψ+m*σ) 0 n := by
  have E : circle (φ+k*(σ+2*π))=circle (φ+k*σ) := by
    rw [show φ+(k:ℝ)*(σ+2*π)=φ+k*σ+k*(2*π) by ring]
    simp [circle,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  rw [E]
  constructor
  · rfl
  · rw [show ψ+(m:ℝ)*(σ+2*π)=ψ+m*σ+m*(2*π) by ring]
    unfold Penrose.spherePoint Penrose.sphereFrame Penrose.turnA Penrose.turnB
    rw [Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

#print axioms actual_scaled_energy
#print axioms branch_family
#print axioms true_circular_limit
#print axioms actual_closed_seam
end AdS5CFT4.Perturbative.SL2Circular
